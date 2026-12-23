import Canon.DefectTQFT.TrivialRT.PointStates.Sanity
import Canon.DefectTQFT.TrivialRT.PointedData.Sanity
import Canon.DefectTQFT.TrivialRT.Ribbonisation.Sanity
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.AlgebraSphere
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.EquatorSpace
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.MatrixSurface
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.Membrane
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerTheory.Restriction
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerTheory.Unique
import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.Comparison
import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.WithoutPoints

/-!
# Tests of the trivial Reshetikhin–Turaev theory

* Every surface and every bordism without points is one in the data without points, and has a
  framing.
* The value of a cylinder is an idempotent, and the space of the surface is its image.
* The basis indices of a disjoint union are pairs, and products go to products of functions.
* Where all weights are one, bordisms have the entries of the source's ribbon graph; so they have on
  the data without completions.
* The space of a surface without strata is the field, and closed bordisms without strata go to one.
* The space of the sphere around the end of a line without sheets is the space of the line; so the
  functor that is the unit everywhere is not the theory.
* The space of a sphere with one circle is the centre of the algebra of the circle.
* The ball around a point exists on the decorated spheres around such a point and on no others.  A
  point in a region, which has a number as its state, multiplies by that number.
* A closed line without sheets in the three-sphere multiplies by the dimension of its space.
* A disc in the three-sphere that ends on a line multiplies by the dimension of the module of the
  line if all weights are one.
* A sphere in the three-sphere multiplies by the counit of the fourth power of its insertion and the
  squares of the weights beside it, one with the `n × n` matrices and no insertions by `n²`.
* On the labels whose state at negative points is zero it is complete for points.
* Two such theories are isomorphic as monoidal functors, and every theory without points extends to
  one; so does that by state sums, read without points.
-/

noncomputable section

namespace DefectTQFT.TrivialRTSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal StratifiedComplex Ribbonisation
  FurtherTheory.EulerRT
open scoped TensorProduct

/-- **Surfaces.**  Every surface in the data with points is one in the data without, and the only
one with its complex.  The value of a cylinder on it is an idempotent, whose image is its space. -/
theorem isIdempotentElem_value :
    (∀ {k : Type} [Field k] (X : DefectObj (trivialRTData k)),
      ∃ S : DefectObj (eulerRTData k), X.complex = S.complex.mapLabel pointedLabel) ∧
    (∀ {k : Type} [Field k] (S : DefectObj (eulerRTData k)), Nonempty (Unique (PointedSurface S))) ∧
    ∀ {k : Type} [Field k] {Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{0} k} [Z.Braided],
      IsTrivialRTTheory Z → ∀ {S : DefectObj (eulerRTData k)} {μ : EndFraming S.complex}
        (W : DefectBordism S S), W.toHom = 𝟙 S → ∀ d : Framing W.complex W.inMap W.outMap μ μ,
          IsIdempotentElem (M := Module.End k _) (value d) ∧
            Nonempty (Z.obj ((addPoints k).obj S) ≃ₗ[k] LinearMap.range (value d)) := by
  refine ⟨fun X => ?_, fun S => ⟨⟨⟨_, rfl⟩, PointedSurface.eq_obj⟩⟩, fun hZ S μ W hW d => ?_⟩
  · obtain ⟨S, rfl⟩ := (addPoints _).exists_obj_eq_of_addsPoints X
    exact ⟨S, rfl⟩
  obtain ⟨ι, ⟨hι, hrange, hmap, -⟩, -⟩ := hZ.exists_isEulerRTTheory
  refine ⟨LinearMap.ext fun g => ?_,
    ⟨(LinearEquiv.ofInjective _ (hι S μ)).trans (LinearEquiv.ofEq _ _ (hrange S μ W d hW))⟩⟩
  obtain ⟨z, hz⟩ := (hrange S μ W d hW).ge ⟨g, rfl⟩
  have h := (hmap S S μ μ W d z).symm.trans (congrArg (ι S μ) (LinearMap.congr_fun (congrArg
    ModuleCat.Hom.hom ((congrArg (((addPoints _).functor ⋙ _).map) hW).trans
      (((addPoints _).functor ⋙ _).map_id S))) z))
  exact (congrArg (value d) hz).symm.trans (h.trans hz)

variable {k : Type} [Field k]

/-- Along the identity only equal framings and basis indices agree. -/
theorem agreeAlong_id_iff {M : StratifiedComplex (trivialRTLabels k PEmpty.{2}) 1}
    {μ ν : EndFraming M} {a b : EndColouring M} :
    Ribbonisation.AgreeAlong id μ a ν b ↔ μ = ν ∧ a = b := by
  refine ⟨fun h => ⟨funext fun p => ?_, Prod.ext (funext fun s => ?_) (funext fun p => ?_)⟩, ?_⟩
  · exact Subtype.ext (Equiv.ext fun t =>
      Fin.ext ((h.2 p p Finset.image_id.symm).2 t t Finset.image_id.symm).symm)
  · exact Fin.ext (h.1 s s Finset.image_id.symm).symm
  · exact Fin.ext (h.2 p p Finset.image_id.symm).1.symm
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun s s' h => ?_, fun p p' h => ?_⟩
    · obtain rfl : s' = s := SurfaceCell.ext_cell (h.trans Finset.image_id)
      rfl
    · obtain rfl : p' = p := LineCell.ext_cell (h.trans Finset.image_id)
      refine ⟨rfl, fun t t' h => ?_⟩
      obtain rfl : t' = t := Subtype.ext (SurfaceCell.ext_cell (h.trans Finset.image_id))
      rfl

/-- Framings of two surfaces give one of their disjoint union, whose basis indices are pairs. -/
theorem exists_pairs {S T : DefectObj (eulerRTData k)}
    (μ : EndFraming S.complex) (ν : EndFraming T.complex) :
    ∃ (ρ : EndFraming (S.tensor T).complex)
      (e : EndColouring S.complex × EndColouring T.complex ≃ EndColouring (S.tensor T).complex),
      ∀ a b, Ribbonisation.AgreeAlong (Nat.bit false) μ a ρ (e (a, b)) ∧
        Ribbonisation.AgreeAlong (Nat.bit true) ν b ρ (e (a, b)) := by
  let h := FurtherTheory.TrivialRT.toPointed k
  let hf := fixesStrata_higherLabel (k := k)
  obtain ⟨ρ, e, he⟩ := exists_restrictsToParts (M := h.obj S) (M' := h.obj T)
    (endFraming hf S.complex μ) (endFraming hf T.complex ν)
  have key : ∀ L, L = ((h.obj S).tensor (h.obj T)).complex → ∃ (ρ : ObjectMarking L)
      (e : ObjectColouring (h.obj S).complex × ObjectColouring (h.obj T).complex ≃
        ObjectColouring L), ∀ a b,
        DefectTQFT.AgreeAlong (2 * ·) (endFraming hf S.complex μ) a ρ (e (a, b)) ∧
          DefectTQFT.AgreeAlong (2 * · + 1) (endFraming hf T.complex ν) b ρ (e (a, b)) := by
    rintro _ rfl
    exact ⟨ρ, e, fun a b => (he a b _).2 rfl⟩
  obtain ⟨ρ, e, hρ⟩ := key ((S.tensor T).complex.mapLabel higherLabel) (h.complex_tensor S T)
  refine ⟨(endFraming hf _).symm ρ, ((endColouring hf _).prodCongr (endColouring hf _)).trans
    (e.trans (endColouring hf _).symm), fun a b => ?_⟩
  have h₀ (c) : endColouring hf (S.tensor T).complex ((endColouring hf _).symm c) = c :=
    (endColouring hf _).apply_symm_apply c
  obtain ⟨h₁, h₂⟩ := hρ (endColouring hf _ a) (endColouring hf _ b)
  rw [← h₀ (e _)] at h₁ h₂
  have h₁ := agreeAlong_of_higherLabel h₁
  have h₂ := agreeAlong_of_higherLabel h₂
  rw [Equiv.symm_apply_apply] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- **Products.**  Framings and basis indices that agree along the identity are equal.  The basis
indices of a disjoint union are pairs, and the function of a product is the product of functions. -/
theorem exists_map_tensor :
    (∀ {k : Type} [Field k] {M : StratifiedComplex (trivialRTLabels k PEmpty.{2}) 1}
      {μ ν : EndFraming M} {a b : EndColouring M},
        Ribbonisation.AgreeAlong id μ a ν b ↔ μ = ν ∧ a = b) ∧
    ∀ {k : Type} [Field k] {Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{0} k} [Z.Braided],
      IsTrivialRTTheory Z → ∀ {S T : DefectObj (eulerRTData k)} (X : PointedSurface S)
        (Y : PointedSurface T), ∃ (i : Z.obj X.1 →ₗ[k] (EndColouring S.complex → k))
          (j : Z.obj Y.1 →ₗ[k] (EndColouring T.complex → k))
          (l : Z.obj (X.1.tensor Y.1) →ₗ[k] (EndColouring (S.tensor T).complex → k))
          (e : EndColouring S.complex × EndColouring T.complex ≃
            EndColouring (S.tensor T).complex),
          Function.Injective i ∧ Function.Injective j ∧ Function.Injective l ∧
            ∀ y z a b, l ((μ Z X.1 Y.1).hom (y ⊗ₜ z)) (e (a, b)) = i y a * j z b := by
  refine ⟨agreeAlong_id_iff, fun hZ S T X Y => ?_⟩
  obtain rfl := X.eq_obj
  obtain rfl := Y.eq_obj
  obtain ⟨ι, hinj, -, -, hprod, -⟩ := hZ
  obtain ⟨μ⟩ := FurtherTheory.EulerRT.nonempty_endFraming S
  obtain ⟨ν⟩ := FurtherTheory.EulerRT.nonempty_endFraming T
  obtain ⟨ρ, e, he⟩ := exists_pairs μ ν
  have h := ((addPoints _).complex_tensor S T).symm
  exact ⟨ι ⟨_, rfl⟩ μ, ι ⟨_, rfl⟩ ν, ι (S := S.tensor T) ⟨_, h⟩ ρ, e, hinj _ _, hinj _ _, hinj _ _,
    fun y z a b => hprod ⟨_, rfl⟩ ⟨_, rfl⟩ h μ ν ρ a b _ (he a b).1 (he a b).2 y z⟩

/-- **Bordisms.**  Every bordism without points between such surfaces is one in the data without
points, which has framings that continue those of its ends. -/
theorem exists_bordism {S T : DefectObj (eulerRTData k)} (X : PointedSurface S)
    (Y : PointedSurface T) (V : DefectBordism X.1 Y.1)
    (hV : ∀ s x, V.complex.label s ≠ some ⟨0, x⟩) (μ : EndFraming S.complex)
    (ν : EndFraming T.complex) :
    ∃ W : DefectBordism S T, Nonempty (Framing W.complex W.inMap W.outMap μ ν) ∧
      V.toPrebordism = .mk (W.complex.mapLabel pointedLabel) W.inMap W.outMap := by
  obtain rfl := X.eq_obj
  obtain rfl := Y.eq_obj
  obtain ⟨W, rfl⟩ := (addPoints k).exists_bordism_eq_of_addsPoints
    (FurtherTheory.pointCount_eq_zero.2 fun v => hV {v})
  exact ⟨W, nonempty_eulerFraming W μ ν, rfl⟩

variable {Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{0} k} [Z.Braided]
  (hZ : IsTrivialRTTheory Z) {S : DefectObj (eulerRTData k)}

include hZ

/-- **The source's theory.**  Where all weights are one, the map of a bordism without points has the
entries of the source's ribbon graph. -/
theorem exists_map_eq_entry :
    ∃ ι : ∀ S : DefectObj (eulerRTData k), EndFraming S.complex →
        Z.obj ((addPoints k).obj S) →ₗ[k] (EndColouring S.complex → k),
      (∀ S μ, Function.Injective (ι S μ)) ∧ ∀ {S T μ ν} (W : DefectBordism S T)
        (d : Framing W.complex W.inMap W.outMap μ ν),
        (∀ s φ, W.complex.label s = some (regionLabel φ) → φ = 1) →
        (∀ t : SurfaceCell W.complex, t.label.euler = 1) → ∀ z b,
          ι T ν ((Z.map ((addPoints k).bordism W).toHom).hom z) b =
            ∑ᶠ a, RibbonisationSanity.entry d a b * ι S μ z a := by
  obtain ⟨ι, ⟨hinj, -, hmap, -⟩, -⟩ := hZ.exists_isEulerRTTheory
  exact ⟨ι, hinj, fun {S T μ ν} W d hφ hψ z b => (congrFun (hmap S T μ ν W d z) b).trans
    (RibbonisationSanity.value_of_weight_eq_one d hφ hψ _ b)⟩

open FurtherTheory.TrivialRT (Insertions defectData) in
/-- **The source's data.**  On the surfaces and bordisms with the labels of the uncompleted theory,
which have no weights and no points, the maps have these entries. -/
theorem exists_map_uncompleted :
    let h := Insertions.eulerMap (1 : Insertions k)
    ∃ ι : ∀ S : DefectObj (defectData k), EndFraming (h.obj S).complex →
        Z.obj ((addPoints k).obj (h.obj S)) →ₗ[k] (EndColouring (h.obj S).complex → k),
      (∀ S μ, Function.Injective (ι S μ)) ∧ ∀ {S T μ ν} (W : DefectBordism S T)
        (d : Framing (h.bordism W).complex W.inMap W.outMap μ ν) z b,
          ι T ν ((Z.map ((addPoints k).bordism (h.bordism W)).toHom).hom z) b =
            ∑ᶠ a, RibbonisationSanity.entry d a b * ι S μ z a := by
  obtain ⟨ι, hinj, hmap⟩ := exists_map_eq_entry hZ
  refine ⟨fun S => ι _, fun S => hinj _, fun {S T μ ν} W d =>
    hmap ((Insertions.eulerMap 1).bordism W) d (fun s φ hs => ?_) fun t => ?_⟩
  · obtain ⟨⟨i, x⟩, -, hx⟩ := Option.map_eq_some_iff.1 hs
    obtain rfl : i = 3 := congrArg Sigma.fst hx
    exact (congrArg ULift.down (eq_of_heq (Sigma.mk.inj hx).2)).symm
  · obtain ⟨⟨i, x⟩, -, hx⟩ := Option.map_eq_some_iff.1 t.label_eq
    obtain rfl : i = 2 := congrArg Sigma.fst hx
    rw [← eq_of_heq (Sigma.mk.inj hx).2]
    rfl

/-- **The source's example.**  The space of a surface without strata is the field. -/
theorem obj_of_isPlain (hS : IsPlain S.complex) :
    Nonempty (Z.obj ((addPoints k).obj S) ≃ₗ[k] k) := by
  obtain ⟨ι, ⟨hinj, hrange, -⟩, -⟩ := hZ.exists_isEulerRTTheory
  have := hS.isEmpty_surfaceCell
  have := hS.isEmpty_lineCell
  let μ : EndFraming S.complex := isEmptyElim
  obtain ⟨d⟩ := nonempty_eulerFraming (DefectBordism.cylinder S) μ μ
  have h := hrange S μ _ d (DefectBordism.toHom_cylinder S)
  have hd : value d = LinearMap.id :=
    LinearMap.ext fun f => funext fun a => hS.cylinder.value_apply d f a a
  rw [hd, LinearMap.range_id, LinearMap.range_eq_top] at h
  let _ : Unique (EndColouring S.complex) :=
    ⟨⟨(isEmptyElim, isEmptyElim)⟩, fun _ => Subsingleton.elim _ _⟩
  exact ⟨(LinearEquiv.ofBijective (ι S μ) ⟨hinj S μ, h⟩).trans (LinearEquiv.funUnique _ k k)⟩

/-- **An example.**  Closed bordisms without strata go to one. -/
theorem map_of_isPlain {W : DefectBordism (DefectObj.empty (eulerRTData k)) (DefectObj.empty _)}
    (hW : IsPlain W.complex) : Z.map ((addPoints k).bordism W).toHom = 𝟙 _ := by
  obtain ⟨ι, ⟨hinj, -, hmap, -⟩, -⟩ := hZ.exists_isEulerRTTheory
  obtain ⟨μ⟩ := FurtherTheory.EulerRT.nonempty_endFraming (DefectObj.empty (eulerRTData k))
  obtain ⟨d⟩ := nonempty_eulerFraming W μ μ
  refine ModuleCat.hom_ext (LinearMap.ext fun z => hinj _ μ ?_)
  exact (hmap _ _ μ μ W d z).trans (funext fun a => hW.value_apply d _ a a)

omit hZ in
/-- **Points.**  A surface bounds the ball around a point exactly if it is the decorated sphere
around such a point.  If there is no other stratum, the point multiplies by its state, a number. -/
theorem exists_isPointBall_iff :
    (∀ {D : DefectData.{1} 3} {S : DefectObj D} {x : D.Label 0} {ε : ℤˣ},
      (∃ B : DefectBordism (DefectObj.empty D) S, IsPointBall B x ε) ↔
        Class.mk S.complex = D.adjacency 0 x ε) ∧
    ∀ {k : Type} [Field k] {Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{0} k} [Z.Braided],
      IsTrivialRTTheory Z → ∀ {S : DefectObj (eulerRTData k)} {x : SignedPointDefect k} {s : ℤˣ}
        {B : DefectBordism (DefectObj.empty _) ((addPoints k).obj S)}
        {W : DefectBordism (DefectObj.empty _) S}, IsPointBall B x s → IsPlain W.complex →
          ∀ hS μ a,
            Z.map B.toHom = (x.1 s).state S hS μ a • Z.map ((addPoints k).bordism W).toHom := by
  refine ⟨⟨fun ⟨_, hB⟩ => FurtherTheory.class_mk_eq_of_isPointBall (isPointBall_iff.1 hB),
    fun h => (FurtherTheory.exists_isPointBall _ _ _ h).imp fun _ => isPointBall_iff.2⟩,
    fun {k _ Z _} hZ {S x s B W} hB hW hS μ a => ?_⟩
  obtain ⟨ι, hι, hball⟩ := hZ.exists_isEulerRTTheory
  have hplain : IsPlain S.complex := fun t y hy =>
    hW _ y ((W.label_out t (mem_faces.2 (Option.isSome_of_eq_some hy))).trans hy)
  have := hplain.isEmpty_surfaceCell
  have := hplain.isEmpty_lineCell
  have : IsEmpty (SurfaceCell (DefectObj.empty (eulerRTData k)).complex) :=
    ⟨fun t => nomatch t.label_eq⟩
  have : IsEmpty (LineCell (DefectObj.empty (eulerRTData k)).complex) :=
    ⟨fun t => nomatch t.label_eq⟩
  let ν : EndFraming (DefectObj.empty (eulerRTData k)).complex := isEmptyElim
  obtain ⟨d⟩ := nonempty_eulerFraming W ν μ
  have hε : ε ((addPoints k).functor ⋙ Z) = ε Z :=
    (congrArg (fun f => ε Z ≫ Z.map f) (FurtherTheory.DefectMap.objIso_self_hom
      (A := DefectObj.empty (trivialRTData k)) rfl)).trans
        ((congrArg (ε Z ≫ ·) (Z.map_id _)).trans (Category.comp_id _))
  have hW' (b) : ι S μ (FurtherTheory.stateOf Z ((addPoints k).bordism W)) b = 1 := by
    have h := (congrFun (hι.2.2.1 _ _ ν μ W d
      ((ε ((addPoints k).functor ⋙ Z)).hom (1 : k))) b).trans
        ((hW.value_apply d _ (isEmptyElim, isEmptyElim) b).trans (unit_apply hι ν _))
    rw [hε] at h
    exact h
  refine (cancel_epi (ε Z)).1 (ModuleCat.hom_ext (LinearMap.ext_ring
    (hι.1 S μ (funext fun b => ?_))))
  refine ((congrFun (hball x s S B (isPointBall_iff.1 hB) hS μ) b).trans ?_).trans
    (congrFun ((ι S μ).map_smul ((x.1 s).state S hS μ a)
      (FurtherTheory.stateOf Z ((addPoints k).bordism W))) b).symm
  exact (congrArg _ (Subsingleton.elim b a)).trans ((mul_one _).symm.trans
    (congrArg ((x.1 s).state S hS μ a * ·) (hW' b).symm))

/-- **An example.**  The space of the sphere around the end of a line without sheets is the space of
the line. -/
theorem obj_endSphere {l : LineMultimodule k} (hl : l.size = 0)
    (hS : S.complex = EndPoint.endSphere (plainRegion k) l) :
    Nonempty (Z.obj ((addPoints k).obj S) ≃ₗ[k] l.carrier) := by
  obtain ⟨ι, ⟨hinj, hrange, -⟩, -⟩ := hZ.exists_isEulerRTTheory
  obtain ⟨μ⟩ := FurtherTheory.EulerRT.nonempty_endFraming S
  obtain ⟨d⟩ := nonempty_eulerFraming (DefectBordism.cylinder S) μ μ
  have hl' : IsLined l S.complex := hS ▸ isLined_endSphere
  have := hl'.isEmpty_surfaceCell
  have hlabel (s) : S.complex.label s = some ⟨1, l⟩ ↔ s = {0} := hS ▸ label_endSphere_iff s
  let p : LineCell S.complex := .mk {0} l ((hlabel _).2 rfl) rfl
  have hp (q : LineCell S.complex) : q = p :=
    LineCell.ext_cell ((hlabel _).1 (hl'.label_eq q ▸ q.label_eq))
  have h := hrange S μ _ d (DefectBordism.toHom_cylinder S)
  have hd : value d = LinearMap.id := LinearMap.ext fun f => funext fun a =>
    value_endSphere hl (congrArg Class.mk hS) (isShell_cylinder S) d f fun q q' => by
      rw [hp q, hp q']
  rw [hd, LinearMap.range_id, LinearMap.range_eq_top] at h
  let e : EndColouring S.complex ≃ Fin l.rank := .ofBijective (fun a => a.2 p)
    ⟨fun a b h => Prod.ext (funext fun s => isEmptyElim s) (funext fun q => hp q ▸ h),
      fun i => ⟨(fun s => isEmptyElim s, fun q => ⟨i, hp q ▸ i.2⟩), rfl⟩⟩
  exact ⟨(LinearEquiv.ofBijective (ι S μ) ⟨hinj S μ, h⟩).trans
    ((LinearEquiv.funCongrLeft k k e.symm).trans (Module.finBasis k l.carrier).equivFun.symm)⟩

/-- **An example.**  The space of a sphere with one circle with the label `σ`, the double cone with
the apices `3` and `4` on the edges of the triangle `012`, is the centre of the algebra of `σ`. -/
theorem exists_obj_equator (σ : SurfaceLabel k) :
    ∃ S : DefectObj (eulerRTData k),
      (∀ s, S.complex.label s =
        if s.Nonempty ∧ s ⊆ Finset.range 5 ∧ ¬ Finset.range 3 ⊆ s ∧ ¬ {3, 4} ⊆ s then
          some (if 3 ∈ s then regionLabel σ.source else if 4 ∈ s then regionLabel σ.target
            else ⟨2, σ⟩) else none) ∧
      Nonempty (Z.obj ((addPoints k).obj S) ≃ₗ[k] Subalgebra.center k σ.carrier) := by
  obtain ⟨ι, ⟨hinj, hrange, -⟩, -⟩ := hZ.exists_isEulerRTTheory
  let S := FurtherTheory.EulerExamples.equatorObj σ
  obtain ⟨μ⟩ := FurtherTheory.EulerRT.nonempty_endFraming S
  obtain ⟨d⟩ := nonempty_eulerFraming (FurtherTheory.thinCylinder S) μ μ
  obtain ⟨e⟩ := FurtherTheory.EulerExamples.Equator.nonempty_range_equiv_center d
  exact ⟨S, FurtherTheory.EulerExamples.label_equator σ,
    ⟨(LinearEquiv.ofInjective _ (hinj S μ)).trans ((LinearEquiv.ofEq _ _
      (hrange S μ _ d (FurtherTheory.toHom_thinCylinder S))).trans e)⟩⟩

/-- **A value.**  A line without sheets that runs around the triangle `012` in the three-sphere, the
boundary of the simplex `01234`, multiplies by the dimension of its space. -/
theorem exists_map_knot {l : LineMultimodule k} (hl : l.size = 0) (hb : l.bulk = 1) :
    ∃ W : DefectBordism (DefectObj.empty (eulerRTData k)) (DefectObj.empty _),
      (∀ s, W.complex.label s = if s ⊆ Finset.range 5 ∧ s.Nonempty ∧ s.card ≤ 4 then
        some (if s ⊆ Finset.range 3 ∧ s.card ≤ 2 then ⟨1, l⟩ else ⟨3, plainRegion k⟩) else none) ∧
      Z.map ((addPoints k).bordism W).toHom = (Module.finrank k l.carrier : k) • 𝟙 _ := by
  obtain ⟨ι, ⟨hinj, -, hmap, -⟩, -⟩ := hZ.exists_isEulerRTTheory
  obtain ⟨μ⟩ := FurtherTheory.EulerRT.nonempty_endFraming (DefectObj.empty (eulerRTData k))
  let W := FurtherTheory.EulerExamples.knotBordism hl
  obtain ⟨d⟩ := nonempty_eulerFraming W μ μ
  refine ⟨W, FurtherTheory.EulerExamples.label_knot hb,
    ModuleCat.hom_ext (LinearMap.ext fun z => hinj _ μ ?_)⟩
  exact (hmap _ _ μ μ W d z).trans ((funext fun a =>
    FurtherTheory.EulerExamples.value_knot hl hb d _ a a).trans (map_smul (ι _ μ) _ z).symm)

/-- **A value.**  A disc in the three-sphere, the triangle `012` in the boundary of the simplex
`01234`, whose edges are a line with a module over the algebra of the disc, multiplies by the
dimension of the module if all weights are one. -/
theorem exists_map_disc {l : LineMultimodule k} (hl : l.size = 1) (i : Fin l.size)
    (hi : (l.sheet i).sign = 1) (hb : l.bulk = 1) (hψ : (l.sheet i).surface.euler = 1) :
    ∃ W : DefectBordism (DefectObj.empty (eulerRTData k)) (DefectObj.empty _),
      (∀ s, W.complex.label s = if s ⊆ Finset.range 5 ∧ s.Nonempty ∧ s.card ≤ 4 then
        some (if s = Finset.range 3 then ⟨2, (l.sheet i).surface⟩
          else if s ⊆ Finset.range 3 then ⟨1, l⟩ else regionLabel 1) else none) ∧
      Z.map ((addPoints k).bordism W).toHom = (Module.finrank k l.carrier : k) • 𝟙 _ := by
  obtain ⟨ι, ⟨hinj, -, hmap, -⟩, -⟩ := hZ.exists_isEulerRTTheory
  obtain ⟨μ⟩ := FurtherTheory.EulerRT.nonempty_endFraming (DefectObj.empty (eulerRTData k))
  obtain ⟨W, hW, h⟩ := FurtherTheory.EulerExamples.exists_membrane hl i hi
  obtain ⟨d⟩ := nonempty_eulerFraming W μ μ
  refine ⟨W, fun s => hb ▸ hW s, ModuleCat.hom_ext (LinearMap.ext fun z => hinj _ μ ?_)⟩
  refine (hmap _ _ μ μ W d z).trans ((funext fun a => (h d _ a a).trans
    (congrArg (· * ι _ μ z a) ?_)).trans (map_smul (ι _ μ) _ z).symm)
  rw [hb, hψ]
  simp [l.act_one]

/-- **A value.**  A sphere with the label `σ` in the three-sphere, the boundary of the tetrahedron
`0123` in the double cone on it with the apices `4` and `5`, multiplies by the counit of the fourth
power of its insertion and by the squares of the weights of the two balls beside it. -/
theorem exists_map_sphere (σ : SurfaceLabel k) :
    ∃ W : DefectBordism (DefectObj.empty (eulerRTData k)) (DefectObj.empty _),
      (∀ s, W.complex.label s =
        if s.Nonempty ∧ s ⊆ Finset.range 6 ∧ ¬ Finset.range 4 ⊆ s ∧ ¬ {4, 5} ⊆ s then
          some (if 4 ∈ s then regionLabel σ.source else if 5 ∈ s then regionLabel σ.target
            else ⟨2, σ⟩) else none) ∧
      Z.map ((addPoints k).bordism W).toHom =
        (σ.source ^ 2 * σ.target ^ 2 * σ.frobenius.counit (σ.euler ^ 4) : k) • 𝟙 _ := by
  obtain ⟨ι, ⟨hinj, -, hmap, -⟩, -⟩ := hZ.exists_isEulerRTTheory
  obtain ⟨μ⟩ := FurtherTheory.EulerRT.nonempty_endFraming (DefectObj.empty (eulerRTData k))
  let W := FurtherTheory.EulerExamples.globeBordism σ
  obtain ⟨d⟩ := nonempty_eulerFraming W μ μ
  refine ⟨W, FurtherTheory.EulerExamples.label_globe σ,
    ModuleCat.hom_ext (LinearMap.ext fun z => hinj _ μ ?_)⟩
  refine (hmap _ _ μ μ W d z).trans ((funext fun a =>
    FurtherTheory.EulerExamples.value_globe d _ a a).trans
      (Eq.trans ?_ (map_smul (ι _ μ) _ z).symm))
  push_cast
  rfl

/-- **The notion fixes the theory.**  Two such theories are isomorphic as monoidal functors. -/
theorem exists_monoidal_iso {Z' : DefectObj (trivialRTData k) ⥤ ModuleCat.{0} k} [Z'.Braided]
    (hZ' : IsTrivialRTTheory Z') : ∃ e : Z ≅ Z', NatTrans.IsMonoidal e.hom := by
  obtain ⟨ι, hι, hx⟩ := hZ.exists_isEulerRTTheory
  obtain ⟨ι', hι', hx'⟩ := hZ'.exists_isEulerRTTheory
  obtain ⟨e, _, heι⟩ := FurtherTheory.EulerRT.exists_iso hι hι'
  refine (FurtherTheory.exists_iso_of_addsPoints e fun ⟨S, x, s, B, hB⟩ => ?_).imp fun _ h => h.1
  obtain ⟨μ⟩ := FurtherTheory.EulerRT.nonempty_endFraming S
  have hS := class_mk_eq_sphere (FurtherTheory.class_mk_eq_of_isPointBall hB)
  refine ModuleCat.hom_ext (LinearMap.ext_ring (hι'.1 S μ ?_))
  exact (heι S μ _).trans ((hx x s S B hB hS μ).trans (hx' x s S B hB hS μ).symm)

omit hZ in
/-- Glued around the ball on its outer end, a shell from a sphere to itself gives the ball. -/
theorem isShell_toHom {S : FurtherTheory.PointSphere (eulerRTData k)} {W : DefectBordism S.1 S.1}
    (hW : IsShell W) : FurtherTheory.IsShell S W.toHom := fun B hB => by
  obtain ⟨e, he⟩ := isShell_iff.1 hW
  rw [he, FurtherTheory.DefectMap.map_isoHom]
  exact FurtherTheory.toHom_comp_isoHom_of_isPointBall hB hB (e.mapLabel _)

/-- **The completion by points given back.**  On the data without points and the labels of points
whose state at negative points is zero the theory is complete for points: these labels are the
invariant states on spheres. -/
theorem exists_isPointComplete :
    ∃ (σ : PointDefect k → FurtherTheory.PointSphere (eulerRTData k))
      (h : FurtherTheory.DefectMap (FurtherTheory.withPoints σ) (trivialRTData k)),
      (∀ x : PointDefect k, h.label 0 x = PointedDataSanity.pointOf 1 x) ∧
      (∀ i : Fin 3, Function.Bijective (h.label i.succ)) ∧
      FurtherTheory.IsPointComplete (h.functor ⋙ Z) := by
  choose R hR hd using fun x : PointDefect k => x.exists_isDefectSphere
  let σ (x : PointDefect k) : FurtherTheory.PointSphere (eulerRTData k) :=
    ⟨⟨R x, (hd x).1⟩, hd x⟩
  have hσ (x : PointDefect k) : Class.mk ((σ x).1.complex.mapLabel (addPoints k).label) =
      (trivialRTData k).adjacency 0 (PointedDataSanity.pointOf 1 x) 1 :=
    congrArg pointedClass (hR x)
  refine ⟨σ, FurtherTheory.extendPoints _ _ hσ, fun x => rfl, fun i => ?_, fun S ψ hψ => ?_⟩
  · match i with
    | 0 | 1 | 2 => exact Function.bijective_id
  obtain ⟨ι, hι, hball⟩ := hZ.exists_isEulerRTTheory
  let e := FurtherTheory.extendPointsIso _ _ hσ
  let T := Z.mapIso (e.app S.1)
  have hT : Function.Injective T.hom.hom := fun a b h => by
    have := congrArg T.inv.hom h
    simpa [← ModuleCat.comp_apply] using this
  obtain ⟨x, hx, hx'⟩ := PointDefect.exists_of_invariant hι S.2 (ψ := T.hom.hom ψ) fun W hW =>
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((Functor.isoWhiskerRight e Z).hom.naturality W.toHom)) ψ).symm.trans
        (congrArg T.hom.hom (hψ W.toHom (isShell_toHom hW)))
  have hstate (y : PointDefect k) (hy : Class.mk S.1.complex = y.sphere)
      (B : DefectBordism (DefectObj.empty (FurtherTheory.withPoints σ))
        ((FurtherTheory.addPoints σ).obj S.1))
      (hB : FurtherTheory.IsPointBall B (D := FurtherTheory.withPoints σ) y 1) (μ) :
      ι S.1 μ (T.hom.hom (FurtherTheory.stateOf ((FurtherTheory.extendPoints _ _ hσ).functor ⋙ Z)
        B)) = y.state S.1 hy μ := by
    obtain ⟨B', hB', h⟩ := FurtherTheory.exists_state_extendPoints (Z₁ := Z) hσ ⟨S.1, y, 1, B, hB⟩
    exact (congrArg (fun f => ι S.1 μ (f.hom (1 : k))) h).trans (hball _ 1 S.1 B' hB' hy μ)
  obtain ⟨μ⟩ := nonempty_endFraming S.1
  refine ⟨x, ⟨(hR x).trans hx.symm, fun B hB => hT (hι.1 S.1 μ ((hstate x hx B hB μ).trans
    (hx' μ)))⟩, fun y ⟨hy, hy'⟩ => ?_⟩
  obtain ⟨B, hB⟩ := FurtherTheory.exists_isPointBall ((FurtherTheory.addPoints σ).obj S.1) y 1
    ((class_mk_eq_mk_iff.2 ((class_mk_eq_mk_iff.1 hy.symm).mapLabel _)).trans
      (FurtherTheory.adjacency_withPoints_one y).symm)
  have hy₀ := hy.symm.trans (hR y)
  exact PointDefectSanity.eq_of_state_eq hy₀ hx μ ((hstate y hy₀ B hB μ).symm.trans
    ((congrArg (fun v => ι S.1 μ (T.hom.hom v)) (hy' B hB)).trans (hx' μ).symm))

omit hZ

/-- **An example.**  For the `n × n` matrices, with no insertions, this number is `n²`. -/
theorem exists_map_matrixSphere {Z : DefectObj (trivialRTData ℚ) ⥤ ModuleCat.{0} ℚ} [Z.Braided]
    (hZ : IsTrivialRTTheory Z) (n : ℕ) [NeZero n] :
    ∃ σ : SurfaceLabel ℚ, Nonempty (σ.carrier ≃ₐ[ℚ] Matrix (Fin n) (Fin n) ℚ) ∧
      ∃ W : DefectBordism (DefectObj.empty (eulerRTData ℚ)) (DefectObj.empty _),
        (∀ s, W.complex.label s =
          if s.Nonempty ∧ s ⊆ Finset.range 6 ∧ ¬ Finset.range 4 ⊆ s ∧ ¬ {4, 5} ⊆ s then
            some (if 4 ∈ s ∨ 5 ∈ s then regionLabel 1 else ⟨2, σ⟩) else none) ∧
        Z.map ((addPoints ℚ).bordism W).toHom = (n ^ 2 : ℚ) • 𝟙 _ := by
  let σ := FurtherTheory.EulerExamples.matrixSurface n 1
  obtain ⟨W, hW, hZW⟩ := exists_map_sphere hZ σ
  refine ⟨σ, ⟨AlgEquiv.refl⟩, W, fun s => (hW s).trans ?_, hZW.trans (congrArg (· • 𝟙 _) ?_)⟩
  · by_cases h4 : 4 ∈ s <;> by_cases h5 : 5 ∈ s <;> simp [h4, h5] <;> rfl
  · have h := FurtherTheory.EulerExamples.counit_euler_pow_matrixSurface n 1 4 1
    rw [mul_one, Units.val_one, one_pow, one_mul] at h
    have h1 : ((σ.source : ℚ) ^ 2 * (σ.target : ℚ) ^ 2) = 1 := by
      change ((1 : ℚˣ) : ℚ) ^ 2 * ((1 : ℚˣ) : ℚ) ^ 2 = 1
      simp
    refine (congrArg₂ (· * ·) h1 h).trans ?_
    change 1 * ((n : ℚ) * Matrix.trace (1 : Matrix (Fin n) (Fin n) ℚ)) = _
    rw [Matrix.trace_one, Fintype.card_fin, one_mul, sq]

/-- **Existence.**  Every theory without points extends to one with points. -/
theorem exists_extension {Z₀ : DefectObj (eulerRTData k) ⥤ ModuleCat.{0} k} [Z₀.Braided]
    {ι : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
      Z₀.obj X →ₗ[k] (EndColouring X.complex → k)} (hι : IsEulerRTTheory Z₀ ι) :
    ∃ (Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{0} k) (_ : Z.Braided)
      (e : (addPoints k).functor ⋙ Z ≅ Z₀), NatTrans.IsMonoidal e.hom ∧ IsTrivialRTTheory Z := by
  obtain ⟨Z, _, e, _, he⟩ := exists_extension_pointDefect hι
  exact ⟨Z, inferInstance, e, inferInstance,
    isTrivialRTTheory_of_isEulerRTTheory (hι.of_iso e) he⟩

/-- **State sums.**  Every trivial theory in the sense of state sums is, on the surfaces and
bordisms without points, the restriction of such a theory. -/
theorem exists_of_stateSums {Z₀ : DefectObj (_root_.trivialRTData k) ⥤ ModuleCat.{0} k} [Z₀.Braided]
    (hZ : Prebordism.IsTrivialRTTheory Z₀) :
    ∃ (Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{0} k) (_ : Z.Braided)
      (e : (addPoints k).functor ⋙ Z ≅ (FurtherTheory.TrivialRT.toPointed k).functor ⋙ Z₀),
      NatTrans.IsMonoidal e.hom ∧ IsTrivialRTTheory Z :=
  let ⟨_, hι, _⟩ := exists_isEulerRTTheory hZ
  exists_extension hι

/-- The unit everywhere. -/
abbrev unitEverywhere (k : Type) [Field k] : DefectObj (trivialRTData k) ⥤ ModuleCat.{0} k :=
  (Functor.const _).obj (𝟙_ (ModuleCat.{0} k))

instance : (unitEverywhere k).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ (ModuleCat.{0} k))
      μIso_hom_natural_left := fun _ _ => by simp
      μIso_hom_natural_right := fun _ _ => by simp
      associativity := fun _ _ _ => by simp [unitors_equal]
      left_unitality := fun _ => by simp
      right_unitality := fun _ => by simp [unitors_equal] }

instance : (unitEverywhere k).Braided where
  braided X Y := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
    change a • b = b • a
    exact mul_comm (G := k) a b

/-- **A non-example.**  The functor that is the unit everywhere is not the theory. -/
theorem not_isTrivialRTTheory_unitEverywhere : ¬ IsTrivialRTTheory (unitEverywhere k) := fun h =>
  have : Subsingleton (PointDefectSanity.bareLine (k := k) PUnit).carrier :=
    inferInstanceAs (Subsingleton PUnit)
  not_subsingleton k (obj_endSphere (S := PointDefectSanity.lineEnd PUnit) h rfl
    rfl).some.toEquiv.subsingleton

end DefectTQFT.TrivialRTSanity

end
