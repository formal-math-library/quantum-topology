/-
Tests of the operations of a picture on embedded cobordisms and on their formal complexes.
-/
import Canon.BarNatan.Bracket.ArcDrawing.Sanity
import Canon.BarNatan.Bracket.EmbeddedCob3Local.Sanity
import Canon.BarNatan.ComplexOperation.Sanity
import Canon.BarNatan.PlanarAlgebra.EmbeddedOperation
import Canon.Lemmas.ComplementaryLemmas.PlanarMorphisms.Renaming
import Canon.Lemmas.BarNatan.ArcDrawing.Composite
import Canon.Lemmas.BarNatan.ArcDrawing.OperationForget
import Canon.Lemmas.BarNatan.ArcDrawing.RadialPicture
import Canon.Lemmas.BarNatan.OperationBaseChange
import Canon.Lemmas.BarNatan.PlanarRadial

/-!
# Tests of the operations of a picture

Values: in each hole one finds the curve or the surface that was placed there, and outside the holes
the strands and vertical walls over them. A complex has the chain objects and the signs of a tensor
product.

Examples: a diameter in an annulus with two radial strands gives a diameter; a torus in each of two
holes side by side gives four times the empty surface.

Things that fail: the operation is not additive in two holes at once.

Properties: a sphere in a hole gives zero; the arcs and circles that arise are those of the abstract
composition of smoothings, and the cobordisms and the complexes those of the abstract operations;
all pictures of one planar arc diagram have the same operation; the annulus with radial strands acts
as the identity; a picture with pictures in its holes acts as the composite; homotopy equivalent
complexes give homotopy equivalent ones.
-/

namespace RefinedNotions.ArcPicture

open CategoryTheory Set Metric BarNatan BarNatan.EmbeddedCob3 CylinderCobordism SphereModels
open ComplementaryLemmas.PlanarMorphisms (radialNatIso)

/-! ### Values -/

section Values

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} (P : ArcPicture ks p)
  {S S' : ∀ i, EmbeddedCob3 (range (markedPoint (ks i)))} {C : Fin d → Set (ℂ × ℝ)}

/-- **The values on curves.** In each hole one finds the curve that was placed there, and outside
the holes the strands. The map `shrink` carries the disc of radius `2`, where the coordinate `w` of
the hole runs, to the unit disc. -/
theorem exists_op_obj_eq (S : ∀ i, EmbeddedCob3 (range (markedPoint (ks i)))) :
    ∃ T : EmbeddedCob3 (range p),
      P.op.obj (fun i => EmbeddedCob3l.of (S i)) = EmbeddedCob3l.of T ∧
      (∀ i w, ‖w‖ ≤ 2 →
        (P.hole i w ∈ EmbeddedCob3.curve T ↔ Underlying.shrink w ∈ EmbeddedCob3.curve (S i))) ∧
      ∀ z, (∀ i w, ‖w‖ ≤ 2 → P.hole i w ≠ z) → (z ∈ EmbeddedCob3.curve T ↔ z ∈ P.strands) := by
  refine ⟨P.placing.obj S, rfl, fun i w hw => P.hole_mem_curve_iff (fun i z hz => ?_) i
    (hw.trans (by norm_num)), fun z hz => P.mem_curve_iff_of_notMem fun i => not_le.1 fun h =>
      hz i _ h (P.hole_coord i z)⟩
  have h := Set.ext_iff.1 (S i).2.2.2.2.2 z
  exact ⟨fun h' => h.1 ⟨h', mem_sphere_zero_iff_norm.2 hz⟩, fun h' => (h.2 h').1⟩

/-- **The values on surfaces.** In the cylinder over each hole one finds the surface that was placed
there, and outside these cylinders vertical walls over the strands. -/
theorem exists_op_map_eq (hC : ∀ i, IsCobordism (range (markedPoint (ks i)))
      (EmbeddedCob3.curve (S' i)) (EmbeddedCob3.curve (S i)) (C i)) (hv : ∀ i, IsVertical (C i)) :
    ∃ (E : Set (ℂ × ℝ)) (hE : IsCobordism (range p)
        (EmbeddedCob3.curve (P.op.obj fun i => EmbeddedCob3l.of (S' i)).as)
        (EmbeddedCob3.curve (P.op.obj fun i => EmbeddedCob3l.of (S i)).as) E) (hEv : IsVertical E),
      P.op.map (X := fun i => EmbeddedCob3l.of (S i)) (Y := fun i => EmbeddedCob3l.of (S' i))
        (fun i => EmbeddedCob3l.homMk (homMk (C i) (hC i) (hv i))) =
          EmbeddedCob3l.homMk (homMk E hE hEv) ∧
      (∀ i w t, ‖w‖ ≤ 2 → ((P.hole i w, t) ∈ E ↔ (Underlying.shrink w, t) ∈ C i)) ∧
      ∀ z t, (∀ i w, ‖w‖ ≤ 2 → P.hole i w ≠ z) →
        ((z, t) ∈ E ↔ z ∈ P.strands ∧ t ∈ Icc (0 : ℝ) 1) := by
  have hs := fun i => (hC i).2.2.2.1
  exact ⟨P.surface C, P.isCobordism_surface hC, P.isVertical_surface hs hv, (P.op_map_homMk _).trans
    (congrArg EmbeddedCob3l.homMk (P.placeMap_homMk hC hv)), fun i w t hw =>
      P.hole_mem_surface_iff hs (fun i => (hC i).2.2.2.2.2.2.2) i (hw.trans (by norm_num)),
    fun z t hz => (P.mem_surface_iff hs).trans (and_comm.trans (and_congr_left fun _ =>
      P.mem_curve_iff_of_notMem fun i => not_le.1 fun h => hz i _ h (P.hole_coord i z)))⟩

/-- **A sphere in one of the holes** gives zero. -/
theorem op_map_sphere (hC : ∀ i, IsCobordism (range (markedPoint (ks i)))
      (EmbeddedCob3.curve (S' i)) (EmbeddedCob3.curve (S i)) (C i)) (hv : ∀ i, IsVertical (C i))
    {i : Fin d} (h : HasSphereComponent (C i)) :
    P.op.map (X := fun i => EmbeddedCob3l.of (S i)) (Y := fun i => EmbeddedCob3l.of (S' i))
      (fun i => EmbeddedCob3l.homMk (homMk (C i) (hC i) (hv i))) = 0 :=
  P.isSlotAdditive_op.map_eq_zero _ i ((EmbeddedCob3l.quotient_map_eq (x' := 0)
    (Or.inl (AddSubgroup.subset_closure ⟨C i, hC i, hv i, h, sub_zero _⟩))).trans
      ((EmbeddedCob3l.quotient _).map_zero _ _))

end Values

/-! ### The abstract operation -/

section Forget

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} {P : ArcPicture ks p}

/-- **The curve that arises** has the arcs and the circles of the composed smoothing. -/
theorem nonempty_iso_smoothing_op {D : ArcDiagram (Fin d) ks k} (hP : P.IsPictureOf D)
    (hD : D.IsDrawable) (S : ∀ i, EmbeddedCob3 (range (markedPoint (ks i)))) :
    Nonempty (((EmbeddedCob3l.forget P.strictMono_arg rfl).obj
      (P.op.obj fun i => EmbeddedCob3l.of (S i))).smoothing.Iso (D.smoothing fun i =>
        Underlying.smoothing (strictMono_arg_markedPoint (ks i)) (S i).2)) :=
  ⟨placeIso hP (fun i => (S i).2) hD⟩

/-- **The cobordisms that arise** are those of the operation of the wiring diagram on abstract
cobordisms. -/
theorem nonempty_op_comp_forget_iso {D : ArcDiagram (Fin d) ks k} (hP : P.IsPictureOf D)
    (hD : D.IsDrawable) : Nonempty (P.op ⋙ EmbeddedCob3l.forget P.strictMono_arg rfl ≅
      Functor.pi (fun i => EmbeddedCob3l.forget (strictMono_arg_markedPoint (ks i)) rfl) ⋙
        D.coblOp hD) :=
  (exists_op_comp_forget_iso hP hD).nonempty

end Forget

/-! ### Planar algebra -/

section Laws

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ}

/-- How a surface lies in the cylinder does not matter modulo the local relations. -/
theorem isEquivalence_forget (P : ArcPicture ks p) :
    (EmbeddedCob3l.forget P.strictMono_arg rfl).IsEquivalence :=
  EmbeddedLocal.isEquivalence_forget P.strictMono_arg rfl fun i =>
    mem_sphere_zero_iff_norm.1 (P.strands_inter_sphere.symm.subset (mem_range_self i)).2

/-- **The picture does not matter**: two pictures of one planar arc diagram have the same
operation. -/
theorem nonempty_op_iso {D : PlanarArcDiagram (Fin d) ks k} (P P' : PictureOf D p) :
    Nonempty (P.op ≅ P'.op) := by
  obtain ⟨c, rfl⟩ := D.exists_mk
  have := P.isEquivalence_forget
  obtain ⟨α⟩ := nonempty_op_comp_forget_iso P.shows.1 c.planar
  obtain ⟨α'⟩ := nonempty_op_comp_forget_iso P'.shows.1 c.planar
  exact ⟨Functor.fullyFaithfulCancelRight _ (α ≪≫ α'.symm)⟩

/-- **The radial picture acts as the identity.** -/
theorem nonempty_op_radialPicture_iso (k : ℕ) :
    Nonempty (Functor.pi' (fun _ : Fin 1 => 𝟭 (EmbeddedCob3l (range (markedPoint k)))) ⋙
      (radialPicture k).op ≅ 𝟭 _) := by
  have := (radialPicture k).isEquivalence_forget
  have hD := ArcDiagram.isDrawable_radial k
  obtain ⟨α⟩ := nonempty_op_comp_forget_iso (isPictureOf_radialPicture k) hD
  let G := EmbeddedCob3l.forget (strictMono_arg_markedPoint k) rfl
  let Δ := Functor.pi' fun _ : Fin 1 => 𝟭 (EmbeddedCob3l (range (markedPoint k)))
  let β : Δ ⋙ (radialPicture k).op ⋙ G ≅ G :=
    Functor.isoWhiskerLeft Δ α ≪≫ Functor.isoWhiskerLeft G (radialNatIso hD)
  exact ⟨Functor.fullyFaithfulCancelRight G β⟩

section Composite

variable (P : ArcPicture ks p) {n : Fin d → ℕ} {ls : ∀ i, Fin (n i) → ℕ}
  (Q : ∀ i, ArcPicture (ls i) (markedPoint (ks i))) (hQ : ∀ i, (Q i).IsSmall)
  {S S' : ∀ x : Σ i, Fin (n i), EmbeddedCob3 (range (markedPoint (ls x.1 x.2)))}

/-- **Pictures in the holes of a picture** act on curves as the composite. -/
theorem op_comp_obj (S : ∀ x : Σ i, Fin (n i), EmbeddedCob3 (range (markedPoint (ls x.1 x.2)))) :
    (P.comp Q hQ).op.obj (fun c => EmbeddedCob3l.of (S (finSigmaFinEquiv.symm c))) =
      P.op.obj fun i => (Q i).op.obj fun j => EmbeddedCob3l.of (S ⟨i, j⟩) :=
  congrArg EmbeddedCob3l.of (eq_of_curve_eq
    (P.curve_comp Q hQ fun i j => EmbeddedCob3.curve (S ⟨i, j⟩)))

/-- **Pictures in the holes of a picture** act on cobordisms as the composite. -/
theorem op_comp_map (f : ∀ x, S x ⟶ S' x) :
    (P.comp Q hQ).op.map (X := fun c => EmbeddedCob3l.of (S (finSigmaFinEquiv.symm c)))
        (Y := fun c => EmbeddedCob3l.of (S' (finSigmaFinEquiv.symm c)))
        (fun c => EmbeddedCob3l.homMk (f (finSigmaFinEquiv.symm c))) =
      eqToHom (P.op_comp_obj Q hQ S) ≫ P.op.map (fun i => (Q i).op.map
        (X := fun j => EmbeddedCob3l.of (S ⟨i, j⟩)) (Y := fun j => EmbeddedCob3l.of (S' ⟨i, j⟩))
          fun j => EmbeddedCob3l.homMk (f ⟨i, j⟩)) ≫ eqToHom (P.op_comp_obj Q hQ S').symm := by
  have key : ∀ {T T₁ T' T₁' : EmbeddedCob3 (range p)} (_ : T = T₁) (_ : T' = T₁') {E E₁}
      (_ : E = E₁) (hE) (hv) (hE₁) (hv₁) (h h'),
      EmbeddedCob3l.homMk (homMk (S := T) (S' := T') E hE hv) = eqToHom h ≫
        EmbeddedCob3l.homMk (homMk (S := T₁) (S' := T₁') E₁ hE₁ hv₁) ≫ eqToHom h' := by
    rintro T _ T' _ rfl rfl E _ rfl hE hv hE₁ hv₁ h h'
    simp
  choose C hC using fun x => Quotient.exists_rep (f x)
  obtain rfl : (fun x => homMk (C x).1 (C x).2.1 (C x).2.2) = f := funext hC
  have hQC := fun i => (Q i).isCobordism_surface fun j => (C ⟨i, j⟩).2.1
  have hQv := fun i => (Q i).isVertical_surface (fun j => (C ⟨i, j⟩).2.1.2.2.2.1)
    fun j => (C ⟨i, j⟩).2.2
  have h1 := congrArg P.op.map (funext fun i => ((Q i).op_map_homMk fun j =>
    homMk (C ⟨i, j⟩).1 (C ⟨i, j⟩).2.1 (C ⟨i, j⟩).2.2).trans
      (congrArg EmbeddedCob3l.homMk ((Q i).placeMap_homMk _ _)))
  have h2 := h1.trans ((P.op_map_homMk _).trans (congrArg EmbeddedCob3l.homMk (P.placeMap_homMk
    (S := fun i => (Q i).placeObj fun j => S ⟨i, j⟩)
    (S' := fun i => (Q i).placeObj fun j => S' ⟨i, j⟩) hQC hQv)))
  rw [h2]
  refine ((P.comp Q hQ).op_map_homMk _).trans ((congrArg EmbeddedCob3l.homMk
    ((P.comp Q hQ).placeMap_homMk _ _)).trans (key ?_ ?_ ?_ _ _ _ _ _ _))
  · exact eq_of_curve_eq (P.curve_comp Q hQ fun i j => EmbeddedCob3.curve (S ⟨i, j⟩))
  · exact eq_of_curve_eq (P.curve_comp Q hQ fun i j => EmbeddedCob3.curve (S' ⟨i, j⟩))
  · exact P.surface_comp Q hQ fun i j => (C ⟨i, j⟩).2.1.2.2.2.1

end Composite

end Laws

/-! ### Formal complexes -/

section Complexes

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} (P : ArcPicture ks p)
  (Ω : ∀ i, Kom (Mat_ (EmbeddedCob3l (range (markedPoint (ks i))))))

/-- **Chain objects.** A summand in degree `r` is what the picture makes of one summand of each
complex, in degrees with the sum `r`. -/
theorem complexOp_X (r : ℤ) (x : ((P.complexOp Ω).obj.X r).ι) :
    ∑ i, ((x.1 i).1 : ℤ) = r ∧ ((P.complexOp Ω).obj.X r).X x =
      P.op.obj fun i => ((Ω i).obj.X (x.1 i).1).X (x.1 i).2 :=
  ⟨x.2, rfl⟩

/-- **The differential** in the hole `i` has the sign of the degrees in the holes before it. -/
theorem complexOp_d_apply_of_eq (r : ℤ)
    (x : (operationObj P.op (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r).ι)
    (y : (operationObj P.op (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) (r + 1)).ι)
    (i : Fin d) (h : ∀ l, l ≠ i → x.1 l = y.1 l) :
    ((P.complexOp Ω).obj.d r (r + 1) :
      Mat_.Hom (operationObj P.op (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r)
        (operationObj P.op (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) (r + 1))) x y =
      (-1 : ℤ) ^ (∑ l ∈ Finset.univ.filter (· < i), ((x.1 l).1 : ℤ)).natAbs •
        P.op.map ((fun l => if hl : l = i
          then (Ω l).obj.d (x.1 l).1 (y.1 l).1 (x.1 l).2 (y.1 l).2
          else eqToHom (by rw [h l hl]) :
          ∀ l, (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (x.1 l) ⟶
            (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (y.1 l)) :
          (fun l => (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (x.1 l)) ⟶
            (fun l => (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (y.1 l))) :=
  ComplexOperationSanity.complexOperation_d_apply_of_eq P.isSlotAdditive_op Ω r x y i h

/-- **Forgetting how the surfaces lie in the cylinder**, one gets the operation of the planar arc
diagram on formal complexes of abstract cobordisms. -/
theorem nonempty_komMapMat_complexOp_iso {D : PlanarArcDiagram (Fin d) ks k} (P : PictureOf D p) :
    Nonempty ((komMapMat (EmbeddedCob3l.forget P.strictMono_arg rfl)).obj (P.complexOp Ω) ≅
      D.complexOp fun i =>
        (komMapMat (EmbeddedCob3l.forget (strictMono_arg_markedPoint (ks i)) rfl)).obj (Ω i)) := by
  obtain ⟨c, rfl⟩ := D.exists_mk
  obtain ⟨α⟩ := nonempty_op_comp_forget_iso P.shows.1 c.planar
  exact nonempty_komMapMat_complexOperation_iso P.isSlotAdditive_op
    (c.toArcDiagram.isSlotAdditive_coblOp c.planar) _ _ α Ω

/-- **Homotopy equivalent complexes** give homotopy equivalent complexes. -/
theorem nonempty_homotopyEquiv_complexOp
    {Ω' : ∀ i, Kom (Mat_ (EmbeddedCob3l (range (markedPoint (ks i)))))}
    (e : ∀ i, HomotopyEquiv (Ω i).obj (Ω' i).obj) :
    Nonempty (HomotopyEquiv (P.complexOp Ω).obj (P.complexOp Ω').obj) :=
  nonempty_homotopyEquiv_complexOperation P.isSlotAdditive_op e

end Complexes

/-! ### Examples -/

section Examples

/-- The diameter joins the two marked points. -/
theorem isSmoothing_diameter : IsSmoothing (range (markedPoint 2)) diameter := by
  have hs : diameter ⊆ closedBall 0 1 := fun z hz => mem_closedBall_zero_iff.2 hz.2
  have hc : IsClosed diameter := (isClosed_eq Complex.continuous_re continuous_const).inter
    (isClosed_le continuous_norm continuous_const)
  refine ⟨finite_range _, (isCompact_closedBall 0 1).of_isClosed_subset hc hs, hs, fun z hz => ?_,
    Set.ext fun z => ⟨fun ⟨h, h'⟩ => ?_, ?_⟩⟩
  · refine ⟨{q | ‖q‖ ≠ 1 ∨ q.im ≠ 0}, Complex.re,
      (isOpen_ne_fun continuous_norm continuous_const).union
        (isOpen_ne_fun Complex.continuous_im continuous_const),
      or_iff_not_imp_right.2 fun h h' => ?_, Complex.reCLM.contDiff, fun q hq => ?_,
      Set.ext fun q => ⟨fun h => ⟨h.2, hs h.1, h.1.1⟩,
        fun h => ⟨⟨h.2.2, mem_closedBall_zero_iff.1 h.2.1⟩, h.1⟩⟩⟩
    · rw [Complex.ext (w := 0) hz.1 (not_not.1 h), norm_zero] at h'
      exact zero_ne_one h'
    · rw [show fderiv ℝ Complex.re q = Complex.reCLM from Complex.reCLM.hasFDerivAt.fderiv]
      rcases hq with h | h
      · exact ⟨1, fun h' => absurd h' h, by simp⟩
      · exact ⟨Complex.I * q, fun _ => by simp; ring, by simpa using h⟩
  · rw [mem_sphere_zero_iff_norm] at h'
    rcases eq_norm_mul_I_or h.1 with h'' | h''
    · exact ⟨1, by rw [markedPoint_two.2, h'', h']; simp⟩
    · exact ⟨0, by rw [markedPoint_two.1, h'', h']; simp⟩
  · rintro ⟨j, rfl⟩
    refine ⟨⟨?_, (norm_markedPoint j).le⟩, mem_sphere_zero_iff_norm.2 (norm_markedPoint j)⟩
    fin_cases j
    · simp [markedPoint_two.1]
    · simp [markedPoint_two.2]

/-- **A diameter in the annulus** with two radial strands gives a diameter. -/
theorem op_annulus_obj :
    annulus.op.obj (fun _ => EmbeddedCob3l.of (EmbeddedCob3.of diameter isSmoothing_diameter)) =
      EmbeddedCob3l.of (EmbeddedCob3.of diameter isSmoothing_diameter) :=
  congrArg EmbeddedCob3l.of (eq_of_curve_eq curve_annulus)

/-- Two holes side by side, without marked points. -/
noncomputable def twoHoles : ArcPicture (fun _ : Fin 2 => 0) (Fin.elim0 : Fin 0 → ℂ) where
  center := ![-1 / 2, 1 / 2]
  axis _ := 1 / 7
  strands := ∅
  strictMono_arg j := j.elim0
  axis_ne_zero _ := by norm_num
  closedBall_subset i := closedBall_subset_ball' (by fin_cases i <;> simp <;> norm_num)
  disjoint i j h := closedBall_disjoint_closedBall (by
    fin_cases i <;> fin_cases j <;> simp_all [dist_eq_norm] <;> norm_num)
  mem_strands_iff _ w _ := iff_of_false (notMem_empty _) fun ⟨j, _⟩ => j.elim0
  isClosed_strands := isClosed_empty
  isNeatCurve p hp := absurd hp.1 (notMem_empty p)
  strands_inter_sphere := by rw [empty_inter, range_eq_empty]

/-- The empty curve. -/
def noCurve {B : Set ℂ} (hB : B = ∅) : EmbeddedCob3 B :=
  EmbeddedCob3.of ∅ (hB ▸ isSmoothing_empty)

/-- A torus. -/
def torusHom {B : Set ℂ} (hB : B = ∅) : noCurve hB ⟶ noCurve hB :=
  homMk torus (hB ▸ isCobordism_torus) isVertical_torus

/-- **The relation `T`**: a torus without other components is twice the empty surface. -/
theorem homMk_torusHom {B : Set ℂ} (hB : B = ∅) :
    EmbeddedCob3l.homMk (torusHom hB) = (2 : ℤ) • 𝟙 (EmbeddedCob3l.of (noCurve hB)) := by
  subst hB
  exact EmbeddedCob3l.homMk_torus _ _

/-- Without marked points the boundary is empty. -/
theorem range_markedPoint_zero : range (markedPoint 0) = ∅ :=
  range_eq_empty _

/-- **A torus in each hole** counts four times. -/
theorem op_twoHoles_torus : twoHoles.op.map
    (X := fun _ => EmbeddedCob3l.of (noCurve range_markedPoint_zero))
    (Y := fun _ => EmbeddedCob3l.of (noCurve range_markedPoint_zero))
    (fun _ => EmbeddedCob3l.homMk (torusHom range_markedPoint_zero)) = (4 : ℤ) • 𝟙 _ := by
  simp only [homMk_torusHom]
  refine (twoHoles.isSlotAdditive_op.map_zsmul (fun _ => 2) fun _ => 𝟙 _).trans ?_
  exact congrArg₂ (· • ·) (by decide) (twoHoles.op.map_id _)

/-- **The operation is not additive in both holes at once.** -/
theorem op_twoHoles_add_ne :
    let f := fun _ : Fin 2 => 𝟙 (EmbeddedCob3l.of (noCurve range_markedPoint_zero))
    twoHoles.op.map (fun i => f i + f i) ≠ twoHoles.op.map f + twoHoles.op.map f := by
  intro f h
  have h1 : twoHoles.op.map (fun i => f i + f i) = (4 : ℤ) • twoHoles.op.map f := by
    simp only [← two_zsmul]
    exact (twoHoles.isSlotAdditive_op.map_zsmul (fun _ => 2) f).trans
      (congrArg (· • _) (by decide))
  rw [h1, ← two_zsmul, ← sub_eq_zero, ← sub_smul] at h
  have h2 := (congrArg ((4 - 2 : ℤ) • ·) (twoHoles.op.map_id _)).symm.trans h
  exact absurd ((EmbeddedCob3l.zsmul_id_eq_zero_iff _ _).1 h2) (by norm_num)

end Examples

end RefinedNotions.ArcPicture
