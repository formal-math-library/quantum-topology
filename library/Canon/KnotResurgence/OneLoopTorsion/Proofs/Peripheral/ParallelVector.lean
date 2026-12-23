/-
The parallel vector on the cusp tori.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Peripheral.SurfacePaths
import Canon.KnotResurgence.OneLoopTorsion.Proofs.LoopHolonomy
import Canon.KnotResurgence.OneLoopTorsion.Proofs.VectorLift
import Canon.Lemmas.Hyperbolic.ProjectiveLift

/-!
# The parallel vector on the cusp tori

With classes `γ t` of paths to the centres and a lift `V` of the developed vertices to `ℂ²`, a
class `c` of paths from the base point to a point of the truncation surface carries the vector of
the vertex of any triangle over the point to a vector of `ℂ²`, well defined up to sign.  It is
parallel along the paths on the surface, so the holonomy of a loop on the surface fixes it up to
sign.

## Main results

* `SpineCalculus.Peripheral.parallelVector_triangle`: independence of the triangle.
* `SpineCalculus.Peripheral.parallelVector_trans`: paths on the surface preserve the vector.
* `SpineCalculus.Peripheral.exists_fixedVector`: the vector fixed by the loops on the surface.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra SpineCalculus.OneLoop
open Matrix
open scoped MatrixGroups unitInterval

namespace SpineCalculus.Peripheral

/-- Two vectors are equal or opposite. -/
def EqUpToSign (u v : Fin 2 → ℂ) : Prop :=
  u = v ∨ u = -v

/-- A vector is equal to itself up to sign. -/
theorem EqUpToSign.refl (u : Fin 2 → ℂ) : EqUpToSign u u :=
  Or.inl rfl

/-- Equality up to sign is symmetric. -/
theorem EqUpToSign.symm {u v : Fin 2 → ℂ} (h : EqUpToSign u v) : EqUpToSign v u :=
  h.imp Eq.symm fun e => by rw [e, neg_neg]

/-- Equality up to sign is transitive. -/
theorem EqUpToSign.trans {u v w : Fin 2 → ℂ} (h : EqUpToSign u v) (h' : EqUpToSign v w) :
    EqUpToSign u w := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [EqUpToSign]

/-- Matrices respect equality up to sign. -/
theorem EqUpToSign.mulVec {u v : Fin 2 → ℂ} (h : EqUpToSign u v) (A : SL(2, ℂ)) :
    EqUpToSign ((A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) ((A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) :=
  h.imp (fun e => by rw [e]) fun e => by rw [e, Matrix.mulVec_neg]

/-- Matrices of one class in `PSL(2, ℂ)` act alike up to sign. -/
theorem eqUpToSign_mulVec_of_coe_eq {A B : SL(2, ℂ)}
    (h : (A : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = B) (v : Fin 2 → ℂ) :
    EqUpToSign ((A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) ((B : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) := by
  rcases (Hyperbolic.Pleated.coe_eq_coe_iff A B).1 h with rfl | rfl
  · exact EqUpToSign.refl _
  · exact Or.inr (by simp [Matrix.neg_mulVec])

/-- A matrix in `SL(2, ℂ)` carries a non-zero vector to a non-zero vector. -/
theorem mulVec_ne_zero_of_specialLinear (A : SL(2, ℂ)) {v : Fin 2 → ℂ} (h : v ≠ 0) :
    (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ≠ 0 := fun e => h <| by
  have h' := congrArg ((A⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).mulVec e
  rwa [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h' 

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M}

/-- Renaming the end of the second class does not change the loop between. -/
theorem loopBetween_cast_right {u v w : M} (A : Path.Homotopic.Quotient x₀ u)
    (B : Path.Homotopic.Quotient x₀ w) (e : v = w) (h : u = v) :
    loopBetween A (B.cast rfl e) h = loopBetween A B (h.trans e) := by
  subst e
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

/-- The vector of the vertex of a triangle, carried back along a class of paths to a point of
it. -/
def triangleVec (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (V : VertexLift T)
    (ρ : FundamentalGroup M x₀ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ) (p : SurfacePoint T)
    (c : Path.Homotopic.Quotient x₀ (surfaceMap T p)) : Fin 2 → ℂ :=
  ((ρ (loopBetween (toPoint T γ p.1.1 (toTetPoint p)) c (tetMap_toTetPoint p))).out :
    Matrix (Fin 2) (Fin 2) ℂ) *ᵥ V.vec p.1.1 p.1.2

/-- The vector at a point of the truncation surface with a class of paths to it. -/
def parallelVector (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (V : VertexLift T)
    (ρ : FundamentalGroup M x₀ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ) {y : M}
    (hy : y ∈ Set.range (surfaceMap T)) (c : Path.Homotopic.Quotient x₀ y) : Fin 2 → ℂ :=
  triangleVec γ V ρ hy.choose (c.cast rfl hy.choose_spec)

variable {γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)} {V : VertexLift T}
  {ρ : FundamentalGroup M x₀ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ}
  (hV : ∀ f, (V.mat f : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop γ f))

/-- A matrix with the class of the composite of two loops, on a vector. -/
theorem eqUpToSign_mulVec_out_mul (g : FundamentalGroup M x₀) {h : FundamentalGroup M x₀}
    {A : SL(2, ℂ)} (hA : (A : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ h) (v : Fin 2 → ℂ) :
    EqUpToSign (((ρ (g * h)).out : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v)
      (((ρ g).out : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ((A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v)) := by
  rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul]
  exact eqUpToSign_mulVec_of_coe_eq
    (by rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq', map_mul, hA]) v

include hV in
/-- At glued points of two triangles the vectors agree up to sign. -/
theorem triangleVec_glue (f : T.Face) (a : Fin 4) (x : trianglePoints a)
    (w : trianglePoints (T.perm f a)) (ha : a ≠ (T.side (f, false)).2)
    (h0 : x.1 (T.side (f, false)).2 = 0) (hw : w.1 = x.1 ∘ (T.perm f).symm) {y : M}
    (c : Path.Homotopic.Quotient x₀ y) (h : surfaceMap T ⟨((T.side (f, false)).1, a), x⟩ = y)
    (h' : surfaceMap T ⟨((T.side (f, true)).1, T.perm f a), w⟩ = y) :
    EqUpToSign (triangleVec γ V ρ ⟨((T.side (f, false)).1, a), x⟩ (c.cast rfl h))
      (triangleVec γ V ρ ⟨((T.side (f, true)).1, T.perm f a), w⟩ (c.cast rfl h')) := by
  subst h
  let p : SurfacePoint T := ⟨((T.side (f, false)).1, a), x⟩
  let q : SurfacePoint T := ⟨((T.side (f, true)).1, T.perm f a), w⟩
  have hpq : tetMap T p.1.1 (toTetPoint p) = tetMap T q.1.1 (toTetPoint q) := h'.symm
  have e : (V.mat f : ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      ρ (loopBetween (toPoint T γ p.1.1 (toTetPoint p)) (toPoint T γ q.1.1 (toTetPoint q))
        hpq) := by
    rw [map_loopBetween_glue hV (t := (T.side (f, false)).1) (b := (T.side (f, false)).2) h0
      (congrArg Prod.fst (T.neighbourSide_side_false f)).symm (toTetPoint q)
      (by rw [T.gluingPerm_side_false]; exact hw) hpq, V.sideMat_side_false]
  rw [triangleVec, ← loopBetween_mul (toPoint T γ p.1.1 (toTetPoint p))
    (toPoint T γ q.1.1 (toTetPoint q)) _ hpq h']
  refine (eqUpToSign_mulVec_out_mul _ e _).trans ?_
  rw [triangleVec, loopBetween_cast_right, Path.Homotopic.Quotient.cast_rfl_rfl]
  exact EqUpToSign.mulVec (V.mat_vec f a ha) _

include hV in
/-- The vectors of two triangles over one point agree up to sign. -/
theorem triangleVec_congr {p q : SurfacePoint T} (h : surfaceMap T p = surfaceMap T q)
    (c : Path.Homotopic.Quotient x₀ (surfaceMap T q)) :
    EqUpToSign (triangleVec γ V ρ p (c.cast rfl h)) (triangleVec γ V ρ q c) := by
  let F : SurfacePoint T → ∀ y, Path.Homotopic.Quotient x₀ y → Set (Fin 2 → ℂ) := fun r y d =>
    {u | ∃ e : surfaceMap T r = y, EqUpToSign u (triangleVec γ V ρ r (d.cast rfl e))}
  have hF : F p = F q := eq_of_surfaceMap_eq F (fun f a x w ha h0 hw => by
    funext y d
    ext u
    have hg := surfaceMap_glue f a x w h0 hw
    exact ⟨fun ⟨e, he⟩ => ⟨hg.symm.trans e,
        he.trans (triangleVec_glue hV f a x w ha h0 hw d e (hg.symm.trans e))⟩,
      fun ⟨e, he⟩ => ⟨hg.trans e,
        he.trans (triangleVec_glue hV f a x w ha h0 hw d (hg.trans e) e).symm⟩⟩) h
  have hp : triangleVec γ V ρ p (c.cast rfl h) ∈ F p _ c := ⟨h, EqUpToSign.refl _⟩
  rw [hF] at hp
  obtain ⟨e, he⟩ := hp
  simpa using he

include hV in
/-- **Well defined**: the parallel vector is that of any triangle over the point, up to sign. -/
theorem parallelVector_triangle {y : M} (hy : y ∈ Set.range (surfaceMap T))
    (c : Path.Homotopic.Quotient x₀ y) (p : SurfacePoint T) (hp : surfaceMap T p = y) :
    parallelVector γ V ρ hy c = triangleVec γ V ρ p (c.cast rfl hp) ∨
      parallelVector γ V ρ hy c = -triangleVec γ V ρ p (c.cast rfl hp) := by
  subst hp
  simpa [parallelVector, EqUpToSign] using triangleVec_congr hV hy.choose_spec c

/-- The parallel vector is not zero. -/
theorem parallelVector_ne_zero {y : M} (hy : y ∈ Set.range (surfaceMap T))
    (c : Path.Homotopic.Quotient x₀ y) : parallelVector γ V ρ hy c ≠ 0 := by
  refine mulVec_ne_zero_of_specialLinear _ fun e => ?_
  obtain ⟨b, hb⟩ := exists_ne hy.choose.1.2
  exact V.brk_ne_zero hy.choose.1.1 b hy.choose.1.2 hb (by simp [e, brk])

/-- Along a segment of a triangle the vector of the triangle is kept. -/
theorem triangleVec_trans_triangleClass (z : T.Tet × Fin 4) (x x' : trianglePoints z.2)
    (c : Path.Homotopic.Quotient x₀ (surfaceMap T ⟨z, x⟩)) :
    triangleVec γ V ρ ⟨z, x'⟩ (c.trans (triangleClass T z x x')) =
      triangleVec γ V ρ ⟨z, x⟩ c := by
  rw [triangleVec, triangleVec]
  congr 4
  rw [← toPoint_trans_tetSeg T γ z.1 (toTetPoint ⟨z, x⟩) (toTetPoint ⟨z, x'⟩)]
  exact loopBetween_trans_trans _ _ _ _ _ _ (Path.Homotopic.Quotient.cast_rfl_rfl _).symm

include hV in
/-- **Parallel along the surface**: a path on the truncation surface keeps the vector up to
sign. -/
theorem parallelVector_trans (hI : ∀ t a, T.ideal t a) {y y' : M} (η : Path y y')
    (hη : ∀ s, η s ∈ T.truncationSurface) (hy : y ∈ Set.range (surfaceMap T))
    (hy' : y' ∈ Set.range (surfaceMap T)) (c : Path.Homotopic.Quotient x₀ y) :
    parallelVector γ V ρ hy' (c.trans (Path.Homotopic.Quotient.mk η)) =
        parallelVector γ V ρ hy c ∨
      parallelVector γ V ρ hy' (c.trans (Path.Homotopic.Quotient.mk η)) =
        -parallelVector γ V ρ hy c := by
  refine surface_path_induction hI (x₀ := x₀) (fun w d => ∀ hw : w ∈ Set.range (surfaceMap T),
    EqUpToSign (parallelVector γ V ρ hw d) (parallelVector γ V ρ hy c))
    (fun z x x' d ih hw => ?_) η hη (fun _ => EqUpToSign.refl _) hy'
  refine EqUpToSign.trans ?_ (ih ⟨⟨z, x⟩, rfl⟩)
  refine EqUpToSign.trans (parallelVector_triangle hV hw _ ⟨z, x'⟩ rfl) (EqUpToSign.symm ?_)
  simpa [triangleVec_trans_triangleClass, EqUpToSign] using
    parallelVector_triangle hV ⟨⟨z, x⟩, rfl⟩ d ⟨z, x⟩ rfl

include hV in
/-- **Loops on the surface fix the vector**: a matrix with the holonomy of the loop at the base
point along a class and a loop on the surface fixes the vector of the class up to sign. -/
theorem mulVec_parallelVector (hI : ∀ t a, T.ideal t a) {y : M} (η : Path y y)
    (hη : ∀ s, η s ∈ T.truncationSurface) (hy : y ∈ Set.range (surfaceMap T))
    (c : Path.Homotopic.Quotient x₀ y) (A : SL(2, ℂ))
    (hA : (A : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (FundamentalGroup.fromPath
      ((c.trans (Path.Homotopic.Quotient.mk η)).trans c.symm))) :
    (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ parallelVector γ V ρ hy c = parallelVector γ V ρ hy c ∨
      (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ parallelVector γ V ρ hy c =
        -parallelVector γ V ρ hy c := by
  obtain ⟨p, hp⟩ := id hy
  subst hp
  have h3 := parallelVector_trans hV hI η hη hy hy c
  have h0 := parallelVector_triangle hV hy c p rfl
  have h1 := parallelVector_triangle hV hy (c.trans (Path.Homotopic.Quotient.mk η)) p rfl
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at h0 h1
  refine ((EqUpToSign.mulVec (EqUpToSign.trans (EqUpToSign.symm h3) h1) A).trans ?_).trans
    (EqUpToSign.symm h0)
  rw [triangleVec, triangleVec, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul]
  refine eqUpToSign_mulVec_of_coe_eq ?_ _
  rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq', hA, ← map_mul]
  refine congrArg ρ ?_
  rw [← loopBetween_mul (toPoint T γ p.1.1 (toTetPoint p))
    (c.trans (Path.Homotopic.Quotient.mk η)) c (tetMap_toTetPoint p) rfl]
  simp [loopBetween]

/-- **The fixed vector of a cusp**: at a point of the truncation surface with a class of paths to
it there is a non-zero vector that the holonomy of every loop on the surface fixes up to sign. -/
theorem exists_fixedVector {z : T.Tet → ℂ} (hI : ∀ t a, T.ideal t a)
    (hz : T.IsCompleteShape z) (hdev : T.HasDevelopingHolonomy z ρ) {y : M}
    (hy : y ∈ T.truncationSurface) (c : Path.Homotopic.Quotient x₀ y) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ η : Path y y, (∀ s, η s ∈ T.truncationSurface) →
      ∀ A : SL(2, ℂ), (A : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (FundamentalGroup.fromPath
        ((c.trans (Path.Homotopic.Quotient.mk η)).trans c.symm)) →
        (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = v ∨ (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = -v := by
  obtain ⟨γ, V, -, hV⟩ := exists_vertexLift hz hdev
  have hy' : y ∈ Set.range (surfaceMap T) := (range_surfaceMap hI).symm ▸ hy
  exact ⟨parallelVector γ V ρ hy' c, parallelVector_ne_zero hy' c,
    fun η hη A hA => mulVec_parallelVector hV hI η hη hy' c A hA⟩

end SpineCalculus.Peripheral

end
