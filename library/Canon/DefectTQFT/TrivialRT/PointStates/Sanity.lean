import Canon.DefectTQFT.TrivialRT.PointStates
import Canon.Lemmas.DefectTQFT.TrivialRT.BareCircle
import Canon.Lemmas.FurtherTheory.TrivialRT.BallStates
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.AddEnd
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.LineRegion
import Canon.Lemmas.FurtherTheory.TrivialRT.RenamedStates
import Canon.Lemmas.FurtherNotions.PointDefects.Shells

/-!
# Tests of the point defects of the trivial theory

* Shells represent the isomorphisms of spheres; they glue to shells, cylinders are shells, and no
  shell contains a point defect.
* For every theory without points the point defects with a given sphere are the vectors in its space
  that no shell changes; they form a vector space.
* For every theory with points the balls around the points of one label give such a point defect.
* In a region of weight one the point defects are the numbers, and those at the end of a line are
  the vectors of the space of the line.
* The states do not depend on the names of the vertices; where two ends of one line meet, they are
  symmetric.
-/

noncomputable section

namespace DefectTQFT.PointDefectSanity

open CategoryTheory StratifiedComplex Ribbonisation FurtherTheory.EulerRT
  FurtherTheory.PointDefects

variable {n : ℕ} {D : DefectData.{0} n} {S S' S'' : DefectObj D}

/-- Shells are the bordisms that represent the isomorphisms of spheres. -/
theorem isShell_iff_exists_isoHom {W : DefectBordism S' S} :
    IsShell W ↔ ∃ e : Iso S'.complex S.complex, W.toHom = isoHom e :=
  isShell_iff

/-- **A law.**  Shells glue to shells, and a cylinder is a shell. -/
theorem isShell_comp {W : DefectBordism S S'} {V : DefectBordism S' S''} (hW : IsShell W)
    (hV : IsShell V) : IsShell (W.comp V) ∧ IsShell (DefectBordism.cylinder S) := by
  obtain ⟨e, he⟩ := isShell_iff.1 hW
  obtain ⟨f, hf⟩ := isShell_iff.1 hV
  refine ⟨isShell_iff.2 ⟨e.trans f, ?_⟩, isShell_cylinder S⟩
  rw [isoHom_trans, ← he, ← hf]
  rfl

/-- **No points inside.**  The strata of a shell are those of the sphere times an interval, so no
shell contains a point defect, whichever labels of points there are. -/
theorem label_ne_point {W : DefectBordism S' S} (hW : IsShell W) (s x) :
    W.complex.label s ≠ some ⟨0, x⟩ :=
  FurtherNotions.PointDefects.label_ne_point_of_isShell hW s x

variable {k : Type} [Field k]

/-- A point defect is determined by its state on one sphere for one numbering of the sheets. -/
theorem eq_of_state_eq {x y : PointDefect k} {S : DefectObj (eulerRTData k)} (hx hy μ)
    (h : x.state S hx μ = y.state S hy μ) : x = y := by
  have key (T : DefectObj (eulerRTData k)) (hT : .mk T.complex = x.sphere) (ν) :
      x.state T hT ν = y.state T (hT.trans (hx.symm.trans hy)) ν := by
    obtain ⟨e⟩ := class_mk_eq_mk_iff.1 (hx.trans hT.symm)
    obtain ⟨W, hW, -⟩ := exists_isShell e
    obtain ⟨d⟩ := nonempty_eulerFraming W μ ν
    rw [← x.value_state hx hT W d hW, h, y.value_state hy _ W d hW]
  obtain ⟨s, _, f, _⟩ := x
  obtain ⟨t, _, g, _⟩ := y
  obtain rfl : s = t := hx.symm.trans hy
  obtain rfl : f = g := funext fun T => funext fun hT => funext fun ν => key T hT ν
  rfl

/-- **A law.**  The states do not depend on the names of the vertices, so they are invariant under
the symmetries of the sphere. -/
theorem state_map (x : PointDefect k) {S T : DefectObj (eulerRTData k)} {f : ℕ → ℕ}
    (hf : Set.InjOn f S.complex.vertices) (hST : T.complex = S.complex.map f) (hT hS) {μ a ν b}
    (h : Ribbonisation.AgreeAlong f μ a ν b) : x.state T hT ν b = x.state S hS μ a :=
  x.state_map hf hST hT hS h

/-- **A non-example.**  The empty surface is not the sphere around a point. -/
theorem sphere_ne_empty (x : PointDefect k) :
    x.sphere ≠ .mk (DefectObj.empty (eulerRTData k)).complex := fun h => by
  obtain ⟨S, hS, -, o, ⟨e⟩⟩ := x.exists_isDefectSphere
  obtain ⟨f⟩ := class_mk_eq_mk_iff.1 (hS.trans h)
  obtain ⟨t, ht⟩ := e.symm.exists_label_eq (s := {0}) (x := ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩) rfl
  obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 ht
  obtain ⟨s, hs⟩ := f.exists_label_eq hy
  exact nomatch hs

/-- **The source's remark.**  The point defects with one sphere form a vector space. -/
theorem exists_add_smul (x y : PointDefect k) (h : x.sphere = y.sphere) (c : k) :
    ∃ (z : PointDefect k) (hz : x.sphere = z.sphere), ∀ S hS μ,
      z.state S (hS.trans hz) μ = x.state S hS μ + c • y.state S (hS.trans h) μ :=
  ⟨⟨x.sphere, x.exists_isDefectSphere, fun S hS μ => x.state S hS μ + c • y.state S (hS.trans h) μ,
    fun {_ _} hS' hS {_ _} W d hW => ((value d).map_add _ _).trans (congrArg₂ (· + ·)
      (x.value_state hS' hS W d hW) (((value d).map_smul c _).trans
        (congrArg (c • ·) (y.value_state (hS'.trans h) (hS.trans h) W d hW))))⟩,
    rfl, fun _ _ _ => rfl⟩

/-- **The source's examples.**  In every theory with points that extends the theory without points,
the balls around the points of one label have the states of a point defect. -/
theorem exists_isPointBall_state {D : DefectData.{1} 3}
    (h : FurtherTheory.DefectMap (eulerRTData k) D) {Z : DefectObj D ⥤ ModuleCat.{0} k} [Z.Braided]
    {ι : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
      (h.functor ⋙ Z).obj X →ₗ[k] (EndColouring X.complex → k)}
    (hZ : IsEulerRTTheory (h.functor ⋙ Z) ι) {p : D.Label 0} {S : DefectObj (eulerRTData k)}
    (hS : IsDefectSphere (eulerRTData k).adjacency (i := 0) S.complex)
    (hp : Class.mk (h.obj S).complex = D.adjacency 0 p 1) :
    ∃ x : PointDefect k, .mk S.complex = x.sphere ∧
      ∀ (T : DefectObj (eulerRTData k)) (B : DefectBordism (DefectObj.empty D) (h.obj T)),
        FurtherTheory.IsPointBall B p 1 →
          ∀ hT μ, x.state T hT μ = ι T μ (FurtherTheory.stateOf Z B) :=
  PointDefect.exists_of_isPointBall h hZ hS hp

/-- **The source's definition.**  For every theory `Z` without points, the point defects with a
given sphere are the vectors in the space of the sphere that no shell changes. -/
theorem exists_equiv_invariant {Z : DefectObj (eulerRTData k) ⥤ ModuleCat.{0} k} [Z.Braided]
    {ι : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
      Z.obj X →ₗ[k] (EndColouring X.complex → k)} (hZ : IsEulerRTTheory Z ι)
    {S : DefectObj (eulerRTData k)}
    (hS : IsDefectSphere (eulerRTData k).adjacency (i := 0) S.complex) :
    ∃ e : {x : PointDefect k // .mk S.complex = x.sphere} ≃
        {ψ : Z.obj S // ∀ W : DefectBordism S S, IsShell W → (Z.map W.toHom).hom ψ = ψ},
      ∀ x μ, x.1.state S x.2 μ = ι S μ (e x) := by
  choose ψ hψ hψ' using fun x : PointDefect k => x.exists_state_eq hZ
  obtain ⟨μ⟩ := nonempty_endFraming S
  refine ⟨.ofBijective (fun x => ⟨ψ x.1 S x.2, fun W => hψ' x.1 S S x.2 x.2 W⟩)
    ⟨fun x y h => Subtype.ext (eq_of_state_eq x.2 y.2 μ ((hψ x.1 S x.2 μ).trans
      ((congrArg (ι S μ) (congrArg Subtype.val h)).trans (hψ y.1 S y.2 μ).symm))), fun v => ?_⟩,
    fun x => hψ x.1 S x.2⟩
  · obtain ⟨x, hx, hx'⟩ := PointDefect.exists_of_invariant hZ hS v.2
    exact ⟨⟨x, hx⟩, Subtype.ext (hZ.1 S μ ((hψ x S hx μ).symm.trans (hx' μ)))⟩

/-- The value of a shell in the region of weight one. -/
theorem value_shell {S' S : DefectObj (eulerRTData k)}
    (hS : Class.mk S.complex = .mk (plainSphere k).complex) {W : DefectBordism S' S}
    (hW : IsShell W) {μ : EndFraming S'.complex} {ν : EndFraming S.complex}
    (d : Framing W.complex W.inMap W.outMap μ ν) (f a b) : value d f b = f a :=
  let ⟨_, e, _⟩ := hW
  ((isPlain_of_mk_eq hS).cylinder.of_iso e).value_apply d f a b

/-- **An example.**  A point defect in the region of weight one is a number, its state on every
triangulation of the sphere around it. -/
theorem exists_equiv_plainSphere :
    ∃ e : {x : PointDefect k // x.sphere = .mk (plainSphere k).complex} ≃ k,
      ∀ x S hS μ a, x.1.state S hS μ a = e x := by
  have h₀ := isPlain_of_mk_eq (S := plainSphere k) rfl
  have := h₀.isEmpty_surfaceCell
  have := h₀.isEmpty_lineCell
  let a₀ : EndColouring (plainSphere k).complex := (isEmptyElim, isEmptyElim)
  have key (x : PointDefect k) (hx : x.sphere = .mk (plainSphere k).complex) (S hS μ a) :
      x.state S hS μ a = x.state (plainSphere k) hx.symm isEmptyElim a₀ := by
    obtain ⟨e⟩ := class_mk_eq_mk_iff.1 (hx.symm.trans hS.symm)
    obtain ⟨W, hW, -⟩ := exists_isShell e
    obtain ⟨d⟩ := nonempty_eulerFraming W isEmptyElim μ
    rw [← x.value_state hx.symm hS W d hW]
    exact value_shell (hS.trans hx) hW d _ a₀ a
  refine ⟨⟨fun x => x.1.state (plainSphere k) x.2.symm isEmptyElim a₀, fun c => ⟨⟨_, ⟨_, rfl,
    EndPoint.isDefectSphere_tetrahedron _⟩, fun _ _ _ _ => c, fun {S' S} hS' hS {μ ν} W d hW => ?_⟩,
    rfl⟩, fun x => Subtype.ext (eq_of_state_eq rfl x.2.symm isEmptyElim (funext fun a =>
      (key x.1 x.2 _ _ _ a).symm)), fun c => rfl⟩, fun x => key x.1 x.2⟩
  have := (isPlain_of_mk_eq hS').isEmpty_surfaceCell
  have := (isPlain_of_mk_eq hS').isEmpty_lineCell
  exact funext fun b => value_shell hS hW d _ (isEmptyElim, isEmptyElim) b

section Line

variable (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- A line without sheets in the region of weight one, labelled by the space `V`. -/
def bareLine : LineMultimodule k where
  size := 0
  sheet i := i.elim0
  bulk := 1
  bulk_eq i := i.elim0
  after_eq i := i.elim0
  carrier := V
  act i := i.elim0
  act_one i := i.elim0
  act_mul i := i.elim0
  act_comm i := i.elim0
  rotate _ _ := LinearEquiv.refl k V
  rotate_eq_refl _ _ _ := rfl
  rotate_add _ _ _ _ _ := rfl
  rotate_act _ _ i := i.elim0

theorem isDefectSphere_lineEnd : IsDefectSphere (eulerRTData k).adjacency (i := 0)
    (EndPoint.endSphere (plainRegion k) (bareLine V)) :=
  EndPoint.isDefectSphere_endSphere _ _ (fun i => i.elim0) (by
    refine Eq.trans (congrArg (fun K => Class.mk (StratifiedComplex.reverse K)) ?_)
      (class_reverse_bareCircle _ _)
    unfold LineMultimodule.lineSphere
    congr 1)

/-- The sphere around the end of this line. -/
def lineEnd : DefectObj (eulerRTData k) :=
  ⟨EndPoint.endSphere (plainRegion k) (bareLine V), (isDefectSphere_lineEnd V).1⟩

variable {V} in
/-- The basis vector with the index `i` on a sphere around the end of this line. -/
def endIndex {S : DefectObj (eulerRTData k)} (hS : Class.mk S.complex = .mk (lineEnd V).complex)
    (i : Fin (bareLine (k := k) V).rank) : EndColouring S.complex :=
  have h : IsLined (bareLine V) S.complex := isLined_endSphere.of_iso (class_mk_eq_mk_iff.1 hS).some
  (fun s => (h.isEmpty_surfaceCell.false s).elim, fun p => ⟨i, (h.label_eq p).symm ▸ i.2⟩)

/-- **An example.**  The point defects at the end of a line are the vectors of its space. -/
theorem exists_equiv_lineEnd :
    ∃ e : {x : PointDefect k // .mk (lineEnd V).complex = x.sphere} ≃ V,
      ∀ x S hS μ a (p : LineCell S.complex),
        x.1.state S hS μ a = (bareLine V).coord (a.2 p) (e x) := by
  let S₀ := lineEnd (k := k) V
  obtain ⟨μ₀⟩ := nonempty_endFraming S₀
  have hp {S : DefectObj (eulerRTData k)} (hS : Class.mk S.complex = .mk S₀.complex) :
      IsLined (bareLine V) S.complex ∧ ∃ p : LineCell S.complex, ∀ q, q = p := by
    obtain ⟨e⟩ := class_mk_eq_mk_iff.1 hS
    have h : IsLined (bareLine V) S.complex := isLined_endSphere.of_iso e
    obtain ⟨v, hv⟩ := exists_vertex_of_iso e label_endSphere_iff rfl
    exact ⟨h, .mk {v} (bareLine V) ((hv _).2 rfl) rfl, fun q => LineCell.ext_cell
      ((hv _).1 (h.label_eq q ▸ q.label_eq))⟩
  have key (x : {x : PointDefect k // .mk (lineEnd V).complex = x.sphere}) (S hS μ)
      (a : EndColouring S.complex) (p : LineCell S.complex) (i : Fin (bareLine (k := k) V).rank)
      (hi : (i : ℕ) = a.2 p) :
      x.1.state S hS μ a = x.1.state S₀ x.2 μ₀ (endIndex rfl i) := by
    obtain ⟨e⟩ := class_mk_eq_mk_iff.1 (x.2.trans hS.symm)
    obtain ⟨W, hW, -⟩ := exists_isShell e
    obtain ⟨d⟩ := nonempty_eulerFraming W μ₀ μ
    obtain ⟨-, q, hq⟩ := hp (hS.trans x.2.symm)
    rw [← x.1.value_state x.2 hS W d hW]
    exact value_endSphere rfl rfl hW d _ fun p' _ => by rw [hq p', ← hq p]; exact hi
  let b := Module.finBasis k V
  have hlt {S : DefectObj (eulerRTData k)} (hS : Class.mk S.complex = .mk S₀.complex)
      (a : EndColouring S.complex) (p : LineCell S.complex) : (a.2 p : ℕ) < Module.finrank k V :=
    (a.2 p).2.trans_eq (congrArg LineMultimodule.rank ((hp hS).1.label_eq p))
  let g (v : V) : PointDefect k := {
    sphere := .mk S₀.complex
    exists_isDefectSphere := ⟨_, rfl, isDefectSphere_lineEnd V⟩
    state S hS μ a := b.coord ⟨a.2 (hp hS).2.choose, hlt hS a _⟩ v
    value_state {S' S} hS' hS {μ ν} W d hW := funext fun a => by
      have h (q) := (hp hS).2.choose_spec q
      refine (value_endSphere rfl hS' hW d _ (a := endIndex hS' ⟨a.2 (hp hS).2.choose, hlt hS a _⟩)
        fun q _ => ?_).trans rfl
      rw [h q]
      rfl }
  refine ⟨(Equiv.ofBijective (fun x i => x.1.state S₀ x.2 μ₀ (endIndex rfl i)) ⟨fun x y h => ?_,
    fun c => ⟨⟨g (b.equivFun.symm c), rfl⟩, funext fun i => b.coord_equivFun_symm i c⟩⟩).trans
      b.equivFun.symm.toEquiv, fun x S hS μ a p => ?_⟩
  · refine Subtype.ext (eq_of_state_eq x.2 y.2 μ₀ (funext fun a => ?_))
    obtain ⟨-, p, -⟩ := hp (S := S₀) rfl
    rw [key x S₀ x.2 μ₀ a p ⟨a.2 p, hlt rfl a p⟩ rfl, key y S₀ y.2 μ₀ a p ⟨a.2 p, hlt rfl a p⟩ rfl]
    exact congrFun h _
  · have h := hlt (hS.trans x.2.symm) a p
    refine (key x S hS μ a p ⟨a.2 p, h⟩ rfl).trans (Eq.trans ?_ (LinearMap.congr_fun
      (dif_pos (c := (a.2 p : ℕ) < (bareLine (k := k) V).rank) h).symm _))
    exact (b.coord_equivFun_symm ⟨a.2 p, h⟩ fun i => x.1.state S₀ x.2 μ₀ (endIndex rfl i)).symm

/-- The sphere around a point at which two of these lines end. -/
def lineEnds : DefectObj (eulerRTData k) :=
  ⟨twoEnds (plainRegion k) (bareLine V), (isDefectSphere_twoEnds (fun i => i.elim0) (by
    refine Eq.trans (congrArg (fun K => Class.mk (StratifiedComplex.reverse K)) ?_)
      (class_reverse_bareCircle _ _)
    unfold LineMultimodule.lineSphere
    congr 1)).1⟩

theorem isLined_lineEnds : IsLined (bareLine (k := k) V) (lineEnds V).complex := fun s x hx => by
  have hx := (label_twoEnds _ s).symm.trans hx
  split_ifs at hx
  · exact .inr (Option.some_inj.1 hx).symm
  · exact .inl (Option.some_inj.1 hx).symm

variable {V} in
/-- The basis vector with the index `i` on one of the two lines and `j` on the other. -/
def endIndices (i j : Fin (bareLine (k := k) V).rank) :
    EndColouring (lineEnds (k := k) V).complex :=
  (fun s => ((isLined_lineEnds V).isEmpty_surfaceCell.false s).elim, fun p =>
    if p.cell = {0} then ⟨i, ((isLined_lineEnds V).label_eq p).symm ▸ i.2⟩
    else ⟨j, ((isLined_lineEnds V).label_eq p).symm ▸ j.2⟩)

/-- **A non-example.**  Where two ends of one line meet, the states are symmetric: no other vectors
of the space of the sphere, the square of that of the line, are point defects. -/
theorem state_endIndices_comm (x : PointDefect k) (hx μ) (i j : Fin (bareLine (k := k) V).rank) :
    x.state (lineEnds V) hx μ (endIndices i j) = x.state (lineEnds V) hx μ (endIndices j i) := by
  have h := isLined_lineEnds (k := k) V
  have hp (p : LineCell (lineEnds (k := k) V).complex) : p.cell = {2} ∨ p.cell = {0} := by
    by_contra hp
    have h' := (label_twoEnds _ p.cell).symm.trans p.label_eq
    rw [if_neg hp] at h'
    split_ifs at h'
    exact absurd (Fin.val_eq_of_eq (congrArg Sigma.fst (Option.some_inj.1 h'))) (by simp)
  have hσ : Function.Injective (· ^^^ 2 : ℕ → ℕ) :=
    Function.Involutive.injective fun v => by simp [Nat.xor_assoc]
  refine x.state_map hσ.injOn (twoEnds_map _) hx hx ⟨fun s => (h.isEmpty_surfaceCell.false s).elim,
    fun p p' hp' => ⟨?_, fun t => (h.isEmpty_surfaceCell.false t.1).elim⟩⟩
  rcases hp p with hp | hp <;> simp [endIndices, hp, hp']

end Line

end DefectTQFT.PointDefectSanity

end
