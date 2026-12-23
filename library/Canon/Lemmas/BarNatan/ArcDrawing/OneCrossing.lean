/-
The formal complexes of the pictures with one crossing and without crossings.
-/
import Canon.BarNatan.Bracket.DrawnBracket
import Mathlib.Algebra.Homology.Double

/-!
# Pictures with at most one crossing

The formal complex of a cube with one coordinate consists of the edge of the cube.  For a picture
with one crossing this edge is a surface whose levels are the strands, together with hyperbolas at
the crossing.

## Main results

* `RefinedNotions.ArcPicture.nonempty_cubeComplex_iso_double`: the complex of a picture with one
  crossing.
* `RefinedNotions.ArcPicture.nonempty_cubeComplex_iso_single`: the complex of a picture without
  crossings.
-/

open CategoryTheory Set BarNatan

noncomputable section

namespace BarNatan

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The inclusion of the only summand of a formal direct sum. -/
def ofOnly {X : C} {M : Mat_ C} (h : ∀ a, X = M.X a) : (Mat_.embedding C).obj X ⟶ M :=
  fun _ a => eqToHom (h a)

/-- A formal direct sum with one summand is this summand. -/
theorem isIso_ofOnly {X : C} {M : Mat_ C} (h : ∀ a, X = M.X a) (hM : ∃ a : M.ι, ∀ b, b = a) :
    IsIso (ofOnly h) := by
  obtain ⟨a, ha⟩ := hM
  refine ⟨show M ⟶ (Mat_.embedding C).obj X from fun a _ => eqToHom (h a).symm, ?_, ?_⟩
  · ext i j
    rw [Mat_.comp_apply, Fintype.sum_eq_single a fun b hb => absurd (ha b) hb]
    exact (eqToHom_trans _ _).trans (Mat_.id_apply_self _ _).symm
  · ext i j
    obtain rfl := (ha i).trans (ha j).symm
    rw [Mat_.comp_apply, Mat_.id_apply_self]
    exact (Fintype.sum_eq_single (α := PUnit) PUnit.unit fun _ h => absurd rfl h).trans
      (eqToHom_trans _ _)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A layer of a cube with one vertex. -/
theorem exists_forall_eq_of_cubeLayer_eq {so : LinearOrder (ι → Bool)} {m j : ℤ} {v : ι → Bool}
    (h : cubeLayer ι m j = {v}) :
    (∀ a, v = cubeVertex so m j a) ∧ ∃ a : Fin (cubeLayer ι m j).card, ∀ b, b = a := by
  refine ⟨fun a => (Finset.mem_singleton.1 (h ▸ cubeVertex_mem so m j a)).symm,
    ⟨0, by rw [h]; simp⟩, fun b => Fin.ext ?_⟩
  have h1 := b.2.trans_eq (congrArg Finset.card h)
  rw [Finset.card_singleton] at h1
  exact Nat.lt_one_iff.1 h1

/-- **The complex of a cube with one coordinate** consists of the edge of the cube. -/
theorem nonempty_cubeComplex_iso_double {X : (Fin 1 → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (he : IsCommCube e) (lo : LinearOrder (Fin 1)) (so : LinearOrder (Fin 1 → Bool)) (m : ℤ) :
    Nonempty (cubeComplex e he lo so m ≅ HomologicalComplex.double
      ((Mat_.embedding C).map (e (fun _ => false) fun _ => true))
      (show (ComplexShape.up ℤ).Rel (-m) (-m + 1) from rfl)) := by
  have h0 : cubeLayer (Fin 1) m (-m) = {fun _ => false} := by
    ext s
    simp only [cubeLayer, neg_add_cancel, Nat.cast_eq_zero, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    revert s
    decide
  have h1 : cubeLayer (Fin 1) m (-m + 1) = {fun _ => true} := by
    ext s
    simp only [cubeLayer, neg_add_cancel_comm, Nat.cast_eq_one, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    revert s
    decide
  obtain ⟨hv0, hu0⟩ := exists_forall_eq_of_cubeLayer_eq (so := so) h0
  obtain ⟨hv1, hu1⟩ := exists_forall_eq_of_cubeLayer_eq (so := so) h1
  set K := cubeComplex e he lo so m
  have key : ∀ v v' (hv : (fun _ => false) = v) (hv' : (fun _ => true) = v'),
      eqToHom (congrArg X hv) ≫ cubeEdge e lo v v' =
        e (fun _ => false) (fun _ => true) ≫ eqToHom (congrArg X hv') := by
    rintro _ _ rfl rfl
    have h2 : cubeSign lo (fun _ => false) (fun _ => true) = 1 := by
      simp [cubeSign]
    rw [cubeEdge_eq e lo (by decide), h2, one_smul]
    simp
  have hne : (-m : ℤ) ≠ -m + 1 := by omega
  have hz : ∀ k, k ≠ -m → k ≠ -m + 1 → Limits.IsZero (K.X k) := fun k h0 h1 =>
    isZero_cubeComplex_X e he lo so m k (by rw [Fintype.card_fin]; omega)
  let φ₀ : (Mat_.embedding C).obj (X fun _ => false) ⟶ cubeObj X so m (-m) :=
    ofOnly fun a => congrArg X (hv0 a)
  let φ₁ : (Mat_.embedding C).obj (X fun _ => true) ⟶ cubeObj X so m (-m + 1) :=
    ofOnly fun a => congrArg X (hv1 a)
  have hφ₀ : IsIso φ₀ := isIso_ofOnly _ hu0
  have hφ₁ : IsIso φ₁ := isIso_ofOnly _ hu1
  have comm : φ₀ ≫ cubeD e lo so m (-m) =
      (Mat_.embedding C).map (e (fun _ => false) fun _ => true) ≫ φ₁ := by
    obtain ⟨a, ha⟩ := hu0
    ext i j
    rw [Mat_.comp_apply, Mat_.comp_apply, Fintype.sum_eq_single a fun b hb => absurd (ha b) hb]
    refine (key _ _ (hv0 a) (hv1 j)).trans ?_
    change _ = ∑ _ : PUnit, e (fun _ => false) (fun _ => true) ≫ eqToHom (congrArg X (hv1 j))
    rw [Finset.univ_unique, Finset.sum_singleton]
  let φ := HomologicalComplex.mkHomFromDouble (show (ComplexShape.up ℤ).Rel (-m) (-m + 1) from rfl)
    hne (K := K) φ₀ φ₁ ((congrArg (φ₀ ≫ ·) (cubeComplex_d e he lo so m (-m))).trans comm)
    fun k hk => by
      have h2 : -m + 1 + 1 = k := hk
      exact (hz k (by omega) (by omega)).eq_of_tgt _ _
  have : ∀ k, IsIso (φ.f k) := fun k => by
    by_cases h0 : k = -m
    · subst h0
      exact (HomologicalComplex.mkHomFromDouble_f₀ _ hne (K := K) φ₀ φ₁ _ _).symm ▸
        IsIso.comp_isIso' inferInstance hφ₀
    by_cases h1 : k = -m + 1
    · subst h1
      exact (HomologicalComplex.mkHomFromDouble_f₁ _ hne (K := K) φ₀ φ₁ _ _).symm ▸
        IsIso.comp_isIso' inferInstance hφ₁
    exact (HomologicalComplex.isZero_double_X _ _ k h0 h1).isIso (hz k h0 h1) _
  have := HomologicalComplex.Hom.isIso_of_components φ
  exact ⟨(asIso φ).symm⟩

/-- **The complex of a cube without coordinates** is the object at its vertex. -/
theorem nonempty_cubeComplex_iso_single {X : (Fin 0 → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (he : IsCommCube e) (lo : LinearOrder (Fin 0)) (so : LinearOrder (Fin 0 → Bool)) (m : ℤ) :
    Nonempty (cubeComplex e he lo so m ≅ (HomologicalComplex.single _ (ComplexShape.up ℤ) (-m)).obj
      ((Mat_.embedding C).obj (X Fin.elim0))) := by
  have h0 : cubeLayer (Fin 0) m (-m) = {Fin.elim0} := by
    ext s
    simp only [cubeLayer, neg_add_cancel, Nat.cast_eq_zero, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    revert s
    decide
  obtain ⟨hv0, hu0⟩ := exists_forall_eq_of_cubeLayer_eq (so := so) h0
  set K := cubeComplex e he lo so m
  have hz : ∀ k, k ≠ -m → Limits.IsZero (K.X k) := fun k h0 =>
    isZero_cubeComplex_X e he lo so m k (by rw [Fintype.card_fin]; omega)
  let φ₀ : (Mat_.embedding C).obj (X Fin.elim0) ⟶ K.X (-m) := ofOnly fun a => congrArg X (hv0 a)
  have hφ₀ : IsIso φ₀ := isIso_ofOnly _ hu0
  let φ := HomologicalComplex.mkHomFromSingle (c := ComplexShape.up ℤ) φ₀ fun k hk =>
    (hz k (by rintro rfl; exact absurd hk (by simp))).eq_of_tgt _ _
  have : ∀ k, IsIso (φ.f k) := fun k => by
    by_cases h0 : k = -m
    · subst h0
      rw [HomologicalComplex.mkHomFromSingle_f]
      infer_instance
    exact (HomologicalComplex.isZero_single_obj_X _ _ _ k h0).isIso (hz k h0) _
  have := HomologicalComplex.Hom.isIso_of_components φ
  exact ⟨(asIso φ).symm⟩

end BarNatan

namespace RefinedNotions.ArcPicture

open EmbeddedCob3

variable {n k : ℕ} {p : Fin k → ℂ}

/-- **The levels of the surface between two smoothings of a picture** are the strands together with
hyperbolas at the crossings.  At a crossing where the smoothing changes, the parameter of the
hyperbola changes its sign at half height. -/
theorem mem_surface_crossingSurface_iff (P : ArcPicture (fun _ : Fin n => 4) p)
    (oddOver σ σ' : Fin n → Bool) {z : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (z, t) ∈ P.surface (fun c => crossingSurface (oddOver c) (σ c) (σ' c)) ↔
      z ∈ P.curve fun c => hyperbola (crossingLevel (oddOver c) (σ c) (σ' c) t) := by
  rw [P.mem_surface_iff fun c => (isCobordism_crossingSurface _ _ _).2.2.2.1, and_iff_right ht]
  have h (c) : {w | (w, t) ∈ crossingSurface (oddOver c) (σ c) (σ' c)} =
      hyperbola (crossingLevel (oddOver c) (σ c) (σ' c) t) :=
    ext fun w => and_iff_left ht
  simp only [h]

/-- **The complex of a picture with one crossing**: the surface with a saddle at the crossing, from
the `0`-smoothing to the `1`-smoothing. -/
theorem nonempty_cubeComplex_iso_double (P : ArcPicture (fun _ : Fin 1 => 4) p)
    (oddOver : Fin 1 → Bool) (lo : LinearOrder (Fin 1)) (so : LinearOrder (Fin 1 → Bool)) (m : ℤ) :
    Nonempty (cubeComplex _ (P.isCommCube_cobordism oddOver) lo so m ≅ HomologicalComplex.double
      ((Mat_.embedding _).map (EmbeddedCob3l.homMk
        (P.cobordism oddOver (fun _ => false) fun _ => true)))
      (show (ComplexShape.up ℤ).Rel (-m) (-m + 1) from rfl)) :=
  BarNatan.nonempty_cubeComplex_iso_double _ _ lo so m

/-- **The complex of a picture without crossings** is the union of its strands. -/
theorem nonempty_cubeComplex_iso_single (P : ArcPicture (fun _ : Fin 0 => 4) p)
    (oddOver : Fin 0 → Bool) (lo : LinearOrder (Fin 0)) (so : LinearOrder (Fin 0 → Bool)) (m : ℤ) :
    ∃ h : CylinderCobordism.IsSmoothing (range p) P.strands,
      Nonempty (cubeComplex _ (P.isCommCube_cobordism oddOver) lo so m ≅
        (HomologicalComplex.single _ (ComplexShape.up ℤ) (-m)).obj
          ((Mat_.embedding _).obj (EmbeddedCob3l.of (of P.strands h)))) := by
  have key {T : Set ℂ} (hT : CylinderCobordism.IsSmoothing (range p) T) (h : T = P.strands) :
      ∃ h : CylinderCobordism.IsSmoothing (range p) P.strands, of T hT = of P.strands h := by
    subst h
    exact ⟨hT, rfl⟩
  obtain ⟨h, h1⟩ := key (P.isSmoothing_curve fun c =>
    isSmoothing_crossingCurve (oddOver c) (Fin.elim0 c)) (by
      rw [curve, iUnion_of_empty, union_empty])
  exact ⟨h, h1 ▸ BarNatan.nonempty_cubeComplex_iso_single _ _ lo so m⟩

end RefinedNotions.ArcPicture

end
