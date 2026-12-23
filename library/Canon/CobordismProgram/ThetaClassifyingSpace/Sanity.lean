import Canon.CobordismProgram.ThetaClassifyingSpace
import Canon.CobordismProgram.CobordismCategory.Sanity
import Canon.Lemmas.CobordismProgram.ChangeOfBundle
import Canon.Lemmas.CobordismProgram.EmptyObjects
import Canon.CobordismProgram.TangentialStructure.Sanity
import Canon.Lemmas.CobordismProgram.FramedPointObjects

/-!
# Tests for the classifying space of the cobordism category of a tangential structure

Its vertices are the objects of the category, a number and a structured manifold; they are those of
the topological cobordism category of a Serre fibration that replaces `θ`. Over the empty space
there are only empty manifolds, and any two vertices span an edge, in either direction. For the
structure of a single line the points are framed and the components are the integers, by the signed
number of points: the framed bordism group of dimension zero. For the identity of `BO(1)`, where a
structure is no more than the tangent line, the two signs lie in one component. Bundle maps are
continuous for the coordinates of `ℝ^∞` exactly when they are for the topology of the union of the
`ℝ^q`.
-/

namespace CobordismProgram.ThetaClassifyingSpaceSanity

open CategoryTheory Bundle HigherBord

noncomputable section

/-- The vertices are the objects of `Cob_θ(d)`: pairs of a number and a `(d-1)`-manifold with a
`θ`-structure. -/
theorem exists_vertices_equiv {d : ℕ} {X : Type} [TopologicalSpace X]
    (θ : C(X, TopCat.infiniteGrassmannian d)) :
    Nonempty ((thetaClassifyingSpace θ).obj (Opposite.op (SimplexCategory.mk 0)) ≃
      CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 0) :=
  ⟨CobordismCategorySanity.classifyingSpaceVertices⟩

/-- **The vertices are the objects of the topological cobordism category** of a Serre fibration that
replaces `θ`: numbers and closed manifolds in `ℝ^∞` with lifts of their stabilised Gauss maps. -/
theorem exists_vertices_equiv_objectSpace {d : ℕ} [NeZero d] {X : Type} [TopologicalSpace X]
    (θ : C(X, TopCat.infiniteGrassmannian d)) : (Topological.frames θ).IsSerreFibration ∧
      (Topological.frames θ).comp (Topological.framesHomotopyEquiv θ).toFun = θ ∧
      ∃ e : (thetaClassifyingSpace θ).obj (Opposite.op (SimplexCategory.mk 0)) ≃
          GMTW.ObjectSpace (Topological.frames θ),
        ∀ v, (StrictLift.object (e v).2).changeBundle (StrictLifts.continuous_fromFrames θ)
          (StrictLifts.exists_fromFrames θ) = v.obj 0 := by
  have h (v : (thetaClassifyingSpace θ).obj (Opposite.op (SimplexCategory.mk 0))) :=
    CobordismCategorySanity.existsUnique_objectSpace θ (v.obj 0)
  refine ⟨Topological.isSerreFibration_frames θ, rfl, Equiv.ofBijective (fun v => (h v).choose)
    ⟨fun v w hvw => ComposableArrows.ext₀ ?_, fun o => ?_⟩, fun v => (h v).choose_spec.1⟩
  · exact (h v).choose_spec.1.symm.trans
      ((congrArg (fun o : GMTW.ObjectSpace (Topological.frames θ) =>
        (StrictLift.object o.2).changeBundle (StrictLifts.continuous_fromFrames θ)
          (StrictLifts.exists_fromFrames θ)) hvw).trans (h w).choose_spec.1)
  · exact ⟨ComposableArrows.mk₀ ((StrictLift.object o.2).changeBundle
      (StrictLifts.continuous_fromFrames θ) (StrictLifts.exists_fromFrames θ)),
        ((h _).choose_spec.2 o rfl).symm⟩

/-- A structure over the empty space forces the manifold to be empty, so the space is connected,
in every dimension. -/
theorem subsingleton_π₀_empty {d : ℕ} (θ : C(Empty, TopCat.infiniteGrassmannian d)) :
    Subsingleton (SSet.π₀ (thetaClassifyingSpace θ)) :=
  subsingleton_π₀_of_forall_cylinder_eq_empty fun _ =>
    Set.eq_empty_of_forall_notMem fun z _ => z.2.proj.elim

/-- Over the empty space every object is a number with the empty manifold. -/
theorem cylinder_vertex_eq_empty {d : ℕ} (θ : C(Empty, TopCat.infiniteGrassmannian d))
    (x : (thetaClassifyingSpace θ).obj (Opposite.op (SimplexCategory.mk 0))) :
    (x.obj 0).cylinder = ∅ :=
  Set.eq_empty_of_forall_notMem fun z _ => z.2.proj.elim

/-- **Over the empty space every two vertices span an edge**, also from a number to a smaller one.
No bordism leads that way, so edges are paths of objects as well as bordisms: the space knows the
topology of the category. -/
theorem nonempty_edge_empty {d : ℕ} (θ : C(Empty, TopCat.infiniteGrassmannian d))
    (x y : (thetaClassifyingSpace θ).obj (Opposite.op (SimplexCategory.mk 0))) :
    Nonempty (SSet.Edge x y) := by
  let a := (x.obj 0).time (ExtSimplex.vertex 0)
  let b := (y.obj 0).time (ExtSimplex.vertex 0)
  let P : CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 1 :=
    { time := fun s => a * s.1 0 + b * s.1 1
      isSmooth_time := ⟨fun v => a * v 0 + b * v 1, (contDiff_const.mul (contDiff_apply ℝ ℝ 0)).add
        (contDiff_const.mul (contDiff_apply ℝ ℝ 1)), fun _ => rfl⟩
      cylinder := ∅
      translate_mem := fun _ _ hz => hz
      isFamily := IsStructuredFamily.empty _ }
  have hext : ∀ (A : CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 0) (i : Fin 2),
      A.time (ExtSimplex.vertex 0) = P.time (ExtSimplex.map (fun _ : Fin 1 => i)
        (ExtSimplex.vertex 0)) → P.pullback (fun _ : Fin 1 => i) = A := fun A i hA =>
    CobObj.ext (funext fun s => by
      obtain rfl : ExtSimplex.vertex 0 = s := Subtype.ext (funext fun j => by
        have hs : s.1 0 = 1 := by simpa using s.2
        rw [Fin.fin_one_eq_zero j, hs]
        simp [ExtSimplex.vertex])
      exact hA.symm) (Set.eq_empty_of_forall_notMem fun z _ => z.2.proj.elim).symm
  obtain ⟨h₁, h₀⟩ := CobordismCategorySanity.classifyingSpace_faces (ComposableArrows.mk₁ (𝟙 P))
  refine ⟨SSet.Edge.mk (ComposableArrows.mk₁ (𝟙 P)) (ComposableArrows.ext₀ (h₁.trans
    (hext _ _ ?_))) (ComposableArrows.ext₀ (h₀.trans (hext _ _ ?_)))⟩
  · show a = a * _ + b * _
    simp [ExtSimplex.map, ExtSimplex.pushforward, ExtSimplex.vertex]
  · show b = a * _ + b * _
    simp [ExtSimplex.map, ExtSimplex.pushforward, ExtSimplex.vertex]

/-- Each point of `X` gives its own object in rank one, a point with the line that `θ` puts
there, so `θ`-structures know the points of `X` and not only their planes. -/
theorem exists_embedding_vertices {X : Type} [TopologicalSpace X]
    (θ : C(X, TopCat.infiniteGrassmannian 1)) :
    Nonempty (X ↪ (thetaClassifyingSpace θ).obj (Opposite.op (SimplexCategory.mk 0))) := by
  let L : ∀ x, EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] TangentialFibre θ x := fun x =>
    LinearEquiv.ofFinrankEq _ _ (by rw [TangentialFibre.finrank_eq, finrank_euclideanSpace_fin])
  let f : X → TotalSpace (EuclideanSpace ℝ (Fin 1)) FramingBundle →
      TotalSpace (EuclideanSpace ℝ (Fin 1)) (TangentialFibre θ) :=
    fun x p => TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x (L x p.snd)
  have hf : ∀ x, Continuous (f x) := fun x => by
    refine (TangentialStructureSanity.continuous_iff_proj_coords _ _).2
      ⟨continuous_const, fun m => ?_⟩
    let g : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
      { toFun := fun u => TangentialFibre.vec (L x u) m
        map_add' := fun u v => by simp [TangentialFibre.vec_add]
        map_smul' := fun c u => by simp [TangentialFibre.vec_smul] }
    exact g.continuous_of_finiteDimensional.comp
      (continuous_snd.comp (Bundle.Trivial.homeomorphProd PUnit.{1} _).continuous)
  have hL : ∀ x (b : PUnit.{1}), ∃ (c : X)
      (M : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] TangentialFibre θ c),
      ∀ v, f x ⟨b, v⟩ = TotalSpace.mk' _ c (M v) := fun x _ => ⟨x, L x, fun _ => rfl⟩
  let A : X → CobObj (EuclideanSpace ℝ (Fin 1)) (TangentialFibre θ) 1 0 :=
    fun x => (FramedPoints.standard 1).changeBundle (hf x) (hL x)
  refine ⟨⟨fun x => ComposableArrows.mk₀ (A x), fun x y hxy => ?_⟩⟩
  have hA : A x = A y := congrArg (fun w => w.obj 0) hxy
  obtain ⟨z, hz⟩ : (FramedPoints.standard 1).cylinder.Nonempty := by
    rw [FramedPoints.standard, FramedPoints.onAxis]
    exact ⟨((((extendZero 1 fun _ : Fin 1 => (0 : ℝ)), (0, ExtSimplex.vertex 0)), (0, 0)),
        FramedPoints.value 0),
      (FramedPoints.mem_atPoint _ _ _ _ _ _).2 ⟨⟨0, one_pos⟩, by simp, rfl, by simp⟩⟩
  have hm : changeValue (f x) z ∈ (A y).cylinder :=
    hA ▸ Set.mem_image_of_mem (changeValue (f x)) hz
  obtain ⟨w, -, hw⟩ := hm
  exact congrArg (fun u => u.2.proj) hw.symm

/-- A structure is continuous for the coordinates of `ℝ^∞` exactly when it is continuous for the
topology of the union of the `ℝ^q`. -/
theorem continuous_structure_iff {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (θ : C(X, TopCat.infiniteGrassmannian d))
    (f : Y → TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)) :
    Continuous f ↔ Continuous fun y =>
      (((f y).proj, TangentialFibre.vec (f y).snd) : X × TopCat.realInfinity) := by
  obtain ⟨h, hh⟩ := TangentialStructureSanity.exists_homeomorph_realInfinity θ
  rw [← h.comp_continuous_iff]
  refine Topology.IsInducing.subtypeVal.continuous_iff.trans ?_
  exact Iff.of_eq (congrArg Continuous (funext fun y => hh (f y)))

open CobordismCategorySanity (axisPlane)

/-- The unit vector of the first axis. -/
def axisVector : ℕ →₀ ℝ :=
  TopCat.finiteCoordinates 1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

/-- The first axis is the line of the unit vector. -/
theorem mem_axisPlane {w : ℕ →₀ ℝ} : w ∈ (axisPlane ()).1 ↔ ∃ c : ℝ, c • axisVector = w := by
  change w ∈ Submodule.span ℝ (Set.range fun _ : Fin 1 => axisVector) ↔ _
  rw [Set.range_const, Submodule.mem_span_singleton]

/-- The first coordinate on the fibre of the first axis. -/
def axisCoord : TangentialFibre axisPlane () ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun v := WithLp.toLp 2 fun _ => TangentialFibre.vec v 0
  map_add' v w := by ext; simp [TangentialFibre.vec_add]
  map_smul' c v := by ext; simp [TangentialFibre.vec_smul]
  invFun u := (⟨u 0 • axisVector, mem_axisPlane.2 ⟨_, rfl⟩⟩ : ↥(axisPlane ()).1)
  left_inv v := by
    obtain ⟨c, hc⟩ := mem_axisPlane.1 (TangentialFibre.vec_mem v)
    refine TangentialFibre.vec_injective ?_
    change TangentialFibre.vec v 0 • axisVector = TangentialFibre.vec v
    rw [← hc]
    simp [axisVector, TopCat.finiteCoordinates_apply]
  right_inv u := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    change u 0 * axisVector 0 = u 0
    simp [axisVector, TopCat.finiteCoordinates_apply]

/-- A structure for a single line read as a framing. -/
def toFraming (p : TotalSpace (EuclideanSpace ℝ (Fin 1)) (TangentialFibre axisPlane)) :
    TotalSpace (EuclideanSpace ℝ (Fin 1)) FramingBundle :=
  TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) PUnit.unit (axisCoord p.snd)

/-- A framing read as a structure for a single line. -/
def ofFraming (p : TotalSpace (EuclideanSpace ℝ (Fin 1)) FramingBundle) :
    TotalSpace (EuclideanSpace ℝ (Fin 1)) (TangentialFibre axisPlane) :=
  TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) () (axisCoord.symm p.snd)

theorem continuous_toFraming : Continuous toFraming :=
  (Bundle.Trivial.homeomorphProd PUnit.{1} _).symm.continuous.comp
    (continuous_const.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
      (continuous_apply 0).comp (TangentialFibre.continuous_vec axisPlane))))

theorem continuous_ofFraming : Continuous ofFraming :=
  continuous_induced_rng.2 (continuous_const.prodMk (continuous_pi fun _ =>
    (((PiLp.continuous_apply 2 _ (0 : Fin 1)).comp
      (continuous_snd.comp (Bundle.Trivial.homeomorphProd PUnit.{1} _).continuous)).mul
        continuous_const).congr fun _ => rfl))

theorem toFraming_linear (x : Unit) :
    ∃ (b : PUnit.{1}) (L : TangentialFibre axisPlane x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1)),
      ∀ v, toFraming ⟨x, v⟩ = TotalSpace.mk' _ (E := FramingBundle) b (L v) :=
  ⟨PUnit.unit, axisCoord, fun _ => rfl⟩

theorem ofFraming_linear (x : PUnit.{1}) :
    ∃ (b : Unit) (L : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] TangentialFibre axisPlane b),
      ∀ v, ofFraming ⟨x, v⟩ = TotalSpace.mk' _ b (L v) :=
  ⟨(), axisCoord.symm, fun _ => rfl⟩

/-- The signed number of points of an object with a structure for a single line. -/
def signedNumber (A : CobObj (EuclideanSpace ℝ (Fin 1)) (TangentialFibre axisPlane) 1 0) : ℤ :=
  GraphInf.signedCount (A.changeBundle continuous_toFraming toFraming_linear).cylinder 0
    (ExtSimplex.vertex 0)

/-- **For the structure of a single line the components are the integers**, by the signed number
of points, and every integer is the number of some object. -/
theorem exists_π₀_equiv_signedNumber :
    ∃ e : SSet.π₀ (thetaClassifyingSpace axisPlane) ≃ ℤ,
      (∀ A, e (SSet.π₀.mk (X := thetaClassifyingSpace axisPlane) (ComposableArrows.mk₀ A)) =
        signedNumber A) ∧ ∀ n : ℤ, ∃ A, signedNumber A = n := by
  have hΦΨ : ∀ p, toFraming (ofFraming p) = p := fun p =>
    congrArg (TotalSpace.mk PUnit.unit) (axisCoord.apply_symm_apply p.snd)
  have hΨΦ : ∀ p, ofFraming (toFraming p) = p := fun p =>
    congrArg (TotalSpace.mk ()) (axisCoord.symm_apply_apply p.snd)
  obtain ⟨φ, hφ⟩ := exists_classifyingSpace_map (d := 1) continuous_toFraming toFraming_linear
  obtain ⟨ψ, hψ⟩ := exists_classifyingSpace_map (d := 1) continuous_ofFraming ofFraming_linear
  have hback : ∀ A : FramedObj 0, (A.changeBundle continuous_ofFraming ofFraming_linear).changeBundle
      continuous_toFraming toFraming_linear = A := by
    intro A
    refine CobObj.ext rfl ?_
    show changeValue toFraming '' (changeValue ofFraming '' A.cylinder) = A.cylinder
    rw [Set.image_image]
    exact (Set.image_congr (g := id) fun z _ => congrArg (Prod.mk z.1) (hΦΨ z.2)).trans (Set.image_id _)
  have hforth : ∀ A : CobObj (EuclideanSpace ℝ (Fin 1)) (TangentialFibre axisPlane) 1 0,
      (A.changeBundle continuous_toFraming toFraming_linear).changeBundle
        continuous_ofFraming ofFraming_linear = A := by
    intro A
    refine CobObj.ext rfl ?_
    show changeValue ofFraming '' (changeValue toFraming '' A.cylinder) = A.cylinder
    rw [Set.image_image]
    exact (Set.image_congr (g := id) fun z _ => congrArg (Prod.mk z.1) (hΨΦ z.2)).trans (Set.image_id _)
  let E : SSet.π₀ (thetaClassifyingSpace axisPlane) ≃ SSet.π₀ framedClassifyingSpace :=
    { toFun := SSet.mapπ₀ φ
      invFun := SSet.mapπ₀ ψ
      left_inv := fun u => by
        obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective u
        obtain ⟨A, rfl⟩ : ∃ A, x = ComposableArrows.mk₀ A := ⟨x.obj 0, ComposableArrows.ext₀ rfl⟩
        exact (congrArg (fun w => SSet.mapπ₀ ψ (SSet.π₀.mk w)) (hφ A)).trans
          ((congrArg SSet.π₀.mk (hψ _)).trans
            (congrArg (fun B => SSet.π₀.mk (X := thetaClassifyingSpace axisPlane)
              (ComposableArrows.mk₀ B)) (hforth A)))
      right_inv := fun u => by
        obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective u
        obtain ⟨A, rfl⟩ : ∃ A, x = ComposableArrows.mk₀ A := ⟨x.obj 0, ComposableArrows.ext₀ rfl⟩
        exact (congrArg (fun w => SSet.mapπ₀ φ (SSet.π₀.mk w)) (hψ A)).trans
          ((congrArg SSet.π₀.mk (hφ _)).trans
            (congrArg (fun B => SSet.π₀.mk (X := framedClassifyingSpace)
              (ComposableArrows.mk₀ B)) (hback A))) }
  obtain ⟨e, he⟩ := FramedPoints.exists_π₀_equiv
  refine ⟨E.trans e, fun A => ?_, fun n =>
    ⟨(FramedPoints.standard n).changeBundle continuous_ofFraming ofFraming_linear, ?_⟩⟩
  · refine Eq.trans (congrArg e ?_) (he _)
    exact congrArg SSet.π₀.mk (hφ A)
  · rw [signedNumber, hback]
    exact FramedPoints.signedCount_standard n

/-- The space of a tangential structure of lines can have infinitely many components. -/
theorem exists_π₀_equiv_int :
    ∃ θ : C(Unit, TopCat.infiniteGrassmannian 1),
      Nonempty (SSet.π₀ (thetaClassifyingSpace θ) ≃ ℤ) :=
  let ⟨e, _⟩ := exists_π₀_equiv_signedNumber
  ⟨axisPlane, ⟨e⟩⟩

/-- For the structure of a single line the space is not connected: a point is not joined to the
empty manifold. -/
theorem exists_not_subsingleton_π₀ :
    ∃ θ : C(Unit, TopCat.infiniteGrassmannian 1),
      ¬ Subsingleton (SSet.π₀ (thetaClassifyingSpace θ)) := by
  obtain ⟨θ, ⟨e⟩⟩ := exists_π₀_equiv_int
  exact ⟨θ, fun h => zero_ne_one (α := ℤ) (e.symm.injective (h.elim _ _))⟩

open TangentialStructureSanity (rotatingLine rotatingLine_pi mem_rotatingLine)

/-- The unit vector at angle `t` in the plane of the first two axes. -/
def turnedVector (t : ℝ) : ℕ →₀ ℝ :=
  TopCat.finiteCoordinates 2 (WithLp.toLp 2 ![Real.cos t, Real.sin t])

/-- A multiple of this vector has that multiple as its product with the vector. -/
theorem smul_turnedVector_dot (t b : ℝ) :
    (b • turnedVector t) 0 * Real.cos t + (b • turnedVector t) 1 * Real.sin t = b := by
  simp only [turnedVector, Finsupp.smul_apply, smul_eq_mul, TopCat.finiteCoordinates_apply,
    dif_pos zero_lt_two, dif_pos one_lt_two]
  simp only [show (⟨0, zero_lt_two⟩ : Fin 2) = 0 from rfl,
    show (⟨1, one_lt_two⟩ : Fin 2) = 1 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination b * Real.cos_sq_add_sin_sq t

/-- The vector with number `b` of the line at angle `t`, in the tautological bundle of `BO(1)`. -/
def turnedValue (t b : ℝ) :
    TotalSpace (EuclideanSpace ℝ (Fin 1))
      (TangentialFibre (ContinuousMap.id (TopCat.infiniteGrassmannian 1))) :=
  ⟨rotatingLine t, (⟨b • turnedVector t, mem_rotatingLine.2 ⟨b, rfl⟩⟩ : ↥(rotatingLine t).1)⟩

theorem continuous_turnedValue : Continuous fun q : ℝ × ℝ => turnedValue q.1 q.2 := by
  refine (TangentialStructureSanity.continuous_iff_proj_coords _ _).2
    ⟨rotatingLine.continuous.comp continuous_fst, fun m => ?_⟩
  change Continuous fun q : ℝ × ℝ =>
    (q.2 • turnedVector q.1) m
  simp only [turnedVector, Finsupp.smul_apply, smul_eq_mul, TopCat.finiteCoordinates_apply]
  refine continuous_snd.mul ?_
  split_ifs with h
  · rcases m with _ | _ | m
    · exact Real.continuous_cos.comp continuous_fst
    · exact Real.continuous_sin.comp continuous_fst
    · omega
  · exact continuous_const

/-- After half a turn the number changes its sign. -/
theorem turnedValue_pi (b : ℝ) : turnedValue Real.pi b = turnedValue 0 (-b) := by
  refine TangentialStructureSanity.eq_of_proj_eq_of_vec_eq _ _ _ rotatingLine_pi ?_
  change b • turnedVector Real.pi = (-b) • turnedVector 0
  rw [neg_smul, ← smul_neg, turnedVector, turnedVector, ← map_neg]
  refine congrArg (b • TopCat.finiteCoordinates 2 ·) ?_
  ext i
  fin_cases i <;> simp

/-- The fibre of the line at angle `t` by its number. -/
def turnedLinear (t : ℝ) : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ]
    TangentialFibre (ContinuousMap.id (TopCat.infiniteGrassmannian 1)) (rotatingLine t) where
  toFun u := (turnedValue t (u 0)).snd
  map_add' u v := TangentialFibre.vec_injective (add_smul (u 0) (v 0) _)
  map_smul' c u := TangentialFibre.vec_injective (mul_smul c (u 0) _)
  invFun w := WithLp.toLp 2 fun _ =>
    TangentialFibre.vec w 0 * Real.cos t + TangentialFibre.vec w 1 * Real.sin t
  left_inv u := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    exact smul_turnedVector_dot t (u 0)
  right_inv w := by
    obtain ⟨c, hc⟩ := mem_rotatingLine.1 (TangentialFibre.vec_mem w)
    refine TangentialFibre.vec_injective ?_
    change (TangentialFibre.vec w 0 * Real.cos t + TangentialFibre.vec w 1 * Real.sin t) •
      turnedVector t = TangentialFibre.vec w
    rw [← hc]
    exact congrArg (· • turnedVector t) (smul_turnedVector_dot t c)

/-- A framing read in the tautological bundle of `BO(1)`, forgetting all but the tangent line. -/
def toTautological (p : TotalSpace (EuclideanSpace ℝ (Fin 1)) FramingBundle) :
    TotalSpace (EuclideanSpace ℝ (Fin 1))
      (TangentialFibre (ContinuousMap.id (TopCat.infiniteGrassmannian 1))) :=
  turnedValue 0 ((p.snd : EuclideanSpace ℝ (Fin 1)) 0)

theorem continuous_toTautological : Continuous toTautological :=
  continuous_turnedValue.comp (f := fun p : TotalSpace (EuclideanSpace ℝ (Fin 1)) FramingBundle =>
    ((0 : ℝ), (p.snd : EuclideanSpace ℝ (Fin 1)) 0)) (continuous_const.prodMk
    ((PiLp.continuous_apply 2 _ (0 : Fin 1)).comp
      (continuous_snd.comp (Bundle.Trivial.homeomorphProd PUnit.{1} _).continuous)))

theorem toTautological_linear (x : PUnit.{1}) :
    ∃ (b : TopCat.infiniteGrassmannian 1)
      (L : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ]
        TangentialFibre (ContinuousMap.id (TopCat.infiniteGrassmannian 1)) b),
      ∀ v, toTautological ⟨x, v⟩ = TotalSpace.mk' _ b (L v) :=
  ⟨rotatingLine 0, turnedLinear 0, fun _ => rfl⟩

/-- **For the identity of `BO(1)` the signs are forgotten**: a point with a structure read from
the framing `+1` and one read from `-1` lie in one component, as a line that makes half a turn
joins them. For the structure of a single line they lie in different ones. -/
theorem joined_opposite_points :
    SSet.π₀.mk (X := thetaClassifyingSpace (ContinuousMap.id (TopCat.infiniteGrassmannian 1)))
        (ComposableArrows.mk₀ ((FramedPoints.standard 1).changeBundle continuous_toTautological
          toTautological_linear)) =
      SSet.π₀.mk (X := thetaClassifyingSpace (ContinuousMap.id (TopCat.infiniteGrassmannian 1)))
        (ComposableArrows.mk₀ ((FramedPoints.standard (-1)).changeBundle continuous_toTautological
          toTautological_linear)) := by
  let P : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ _ _ => 0
  have hP : ∀ s : ExtSimplex 1, Function.Injective fun i => FramedPoints.position P i s.1 :=
    fun _ => Function.injective_of_subsingleton _
  let f : verticalBundle (FramedPoints.points P) → TotalSpace (EuclideanSpace ℝ (Fin 1))
      (TangentialFibre (ContinuousMap.id (TopCat.infiniteGrassmannian 1))) :=
    fun q => turnedValue (Real.pi * q.1.1.2.2.1 1) (q.1.2.2 0)
  have hf : IsBundleMap (EuclideanSpace ℝ (Fin 1)) (FramedPoints.points P) f := by
    refine ⟨continuous_turnedValue.comp
      (f := fun q : verticalBundle (FramedPoints.points P) =>
        (Real.pi * q.1.1.2.2.1 1, q.1.2.2 0))
      ((continuous_const.mul ((continuous_apply 1).comp (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp
          continuous_subtype_val)))))).prodMk ((continuous_apply 0).comp
            (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))), fun x => ?_⟩
    let L : verticalSpace (FramedPoints.points P) x.1 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      { toFun := fun v => WithLp.toLp 2 v.1.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun u => ⟨(0, WithLp.ofLp u),
          (FramedPoints.mem_verticalSpace_points hP x.2 _).2 rfl⟩
        left_inv := fun v => Subtype.ext (Prod.ext
          ((FramedPoints.mem_verticalSpace_points hP x.2 _).1 v.2).symm rfl)
        right_inv := fun _ => rfl }
    exact ⟨rotatingLine (Real.pi * x.1.2.2.1 1), L.trans (turnedLinear _), fun v => rfl⟩
  have hmem : ∀ z, z ∈ bundleGraph f ↔ z.1.1.1 = 0 ∧ z.1.2.1 = 0 ∧
      z.2 = turnedValue (Real.pi * (graphParam z).1 1) (z.1.2.2 0) := by
    have h0 : extendZero 1 (0 : Fin 1 → ℝ) = 0 := funext fun j => by simp [extendZero]
    have hpos : ∀ i v, FramedPoints.position P i v = 0 := fun i v => by
      funext m
      simp [FramedPoints.position_apply, P]
    intro z
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨i, hi⟩ := q.2.1
      refine ⟨?_, ?_, rfl⟩
      · change extendZero 1 q.1.1.1 = 0
        rw [hi, hpos, h0]
      · change extendZero 1 q.1.2.1 = 0
        rw [(FramedPoints.mem_verticalSpace_points hP q.2.1 _).1 q.2.2, h0]
    · rintro ⟨h1, h2, h3⟩
      let x : Total 1 1 1 := (0, z.1.1.2)
      have hx : x ∈ FramedPoints.points P := ⟨0, (hpos 0 _).symm⟩
      exact ⟨⟨(x, (0, z.1.2.2)), hx, (FramedPoints.mem_verticalSpace_points hP hx _).2 rfl⟩,
        Prod.ext (Prod.ext (Prod.ext (h0.trans h1.symm) rfl) (Prod.ext (h0.trans h2.symm) rfl))
          h3.symm⟩
  let T : CobObj (EuclideanSpace ℝ (Fin 1))
      (TangentialFibre (ContinuousMap.id (TopCat.infiniteGrassmannian 1))) 1 1 :=
    { time := fun _ => 0
      isSmooth_time := ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
      cylinder := bundleGraph f
      translate_mem := fun c z hz => by rw [hmem] at hz ⊢; exact hz
      isFamily := .of_isFamily (FramedPoints.isFamily_points hP) hf rfl }
  have hend : ∀ (j : Fin 2) (n : ℤ) (σ : ℝ), n.natAbs = 1 → (if 0 ≤ n then (1 : ℝ) else -1) = σ →
      (∀ b, turnedValue (Real.pi * (ExtSimplex.vertex j).1 1) b = turnedValue 0 (σ * b)) →
      T.pullback (fun _ : Fin 1 => j) = (FramedPoints.standard n).changeBundle
        continuous_toTautological toTautological_linear := by
    intro j n σ hn hσ hj
    have hmap : ∀ s : ExtSimplex 0,
        ExtSimplex.map (fun _ : Fin 1 => j) s = ExtSimplex.vertex j := fun s => by
      have hs : s.1 0 = 1 := by simpa using s.2
      refine Subtype.ext (funext fun a => ?_)
      fin_cases a <;> fin_cases j <;>
        simp [ExtSimplex.map, ExtSimplex.pushforward, ExtSimplex.vertex, hs]
    refine CobObj.ext (funext fun s => rfl) (Set.ext fun z => ?_)
    change GraphInf.map (fun _ : Fin 1 => j) z ∈ bundleGraph f ↔ _
    rw [hmem]
    have hstd : ∀ y : LineGraph 0, y ∈ (FramedPoints.standard n).cylinder ↔
        y.1.1.1 = 0 ∧ y.1.2.1 = 0 ∧ y.2 = FramedPoints.value (σ * y.1.2.2 0) := by
      intro y
      rw [FramedPoints.standard, FramedPoints.onAxis, FramedPoints.mem_atPoint]
      simp only [hσ]
      have hz : ∀ i : Fin n.natAbs, extendZero 1 (fun _ : Fin 1 => ((i : ℕ) : ℝ)) = 0 := fun i => by
        have hi : (i : ℕ) = 0 := by omega
        funext m
        simp [extendZero, hi]
      simp only [hz]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, by omega⟩, h⟩⟩
    change z.1.1.1 = 0 ∧ z.1.2.1 = 0 ∧
      z.2 = turnedValue (Real.pi * (ExtSimplex.map _ (graphParam z)).1 1) (z.1.2.2 0) ↔ _
    rw [hmap, hj]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(z.1, FramedPoints.value (σ * z.1.2.2 0)), (hstd _).2 ⟨h1, h2, rfl⟩,
        Prod.ext rfl h3.symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h1, h2, h3⟩ := (hstd y).1 hy
      exact ⟨h1, h2, congrArg toTautological h3⟩
  have h0 := hend 0 1 1 rfl (if_pos zero_le_one) fun b => by simp [ExtSimplex.vertex]
  have h1 := hend 1 (-1) (-1) rfl (if_neg (by decide)) fun b => by
    simp [ExtSimplex.vertex, turnedValue_pi]
  have h := component_eq_of_hom (𝟙 T)
  rw [h0, h1] at h
  exact h

end

end CobordismProgram.ThetaClassifyingSpaceSanity
