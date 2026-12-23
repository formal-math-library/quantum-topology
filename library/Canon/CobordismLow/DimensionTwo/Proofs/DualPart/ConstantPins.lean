import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinConjugation
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedSquares
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism

/-!
# Values as 1-morphisms of the pinned space

A point of the objects of a bisimplicial space has a pin with its own mark and the constant path,
and so every point of a level has pins with the marks of its vertices, naturally in the simplicial
operators and in maps of spaces.  An edge thus is a 1-morphism between its two ends; triangles are
composites and degenerate edges identities.  Any other pins of an edge in the same path component
give the same 1-morphism up to invertible ones on both sides.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.pinPoint`, `pinAt`: the pins with constant paths.
* `CobordismLow.DimensionTwo.DualPart.valueArr`: an edge as a 1-morphism between its ends.
* `CobordismLow.DimensionTwo.DualPart.nonempty_valueArr_comp_iso`, `nonempty_valueArr_id_iso`.
* `CobordismLow.DimensionTwo.DualPart.exists_conj_valueArr`: other pins of an edge.
* `CobordismLow.DimensionTwo.DualPart.isInvertible_of_π₀_eq_degenerate`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge SSet.modelCategoryQuillen

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

/-- The pin of a point with its own mark and the constant path, as a map. -/
theorem const_comp_vertexLeg (x : levelPoint Y 0) :
    (SSet.const x : Δ[0] ⟶ _) ≫ ((vertexLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌) =
      (vertexPower.lift (op ⦋0⦌) (fun _ => (SSet.const x :
          Δ[0] ⟶ (discreteSpace (levelPoint Y 0)).obj (op ⦋0⦌))) :
        Δ[0] ⟶ ((vertexRows (discreteSpace (levelPoint Y 0))).obj (op ⦋0⦌)).obj (op ⦋0⦌)) ≫
        ((markLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌) := by
  refine vertexPower.hom_ext fun v => ?_
  obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  change SSet.const x ≫ (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) =
    _ ≫ (vertexPower.obj (op ⦋0⦌)).map ((pointsMap (Y _⦋0⦌)).app (op ⦋0⦌)) ≫ _
  rw [vertexPower.map_π, ← Category.assoc, vertexPower.lift_π, SSet.const_comp, SSet.const_comp]
  refine congrArg SSet.const ?_
  simp only [pointsMap]
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  erw [discreteVertexMap_app_zero]
  rw [SimplexCategory.const_eq_id, op_id]
  simp only [CategoryTheory.Functor.map_id]
  rfl

/-- The pin of a point with its own mark and the constant path. -/
def pinPoint (x : levelPoint Y 0) : levelPoint (pinned Y) 0 :=
  SSet.yonedaEquiv (hoPullback.lift (const_comp_vertexLeg x))

/-- The map of the constant pin is the lift. -/
theorem const_pinPoint (x : levelPoint Y 0) :
    (SSet.const (pinPoint x) : Δ[0] ⟶ ((pinned Y) _⦋0⦌) _⦋0⦌) =
      hoPullback.lift (const_comp_vertexLeg x) :=
  (eq_const_yonedaEquiv (hoPullback.lift (const_comp_vertexLeg x))).symm

/-- The constant pin lies over its point. -/
@[simp]
theorem mapPoint_pinnedι_pinPoint (x : levelPoint Y 0) :
    mapPoint (pinnedι Y) (pinPoint x) = x := by
  refine eq_of_const_eq (K := (Y _⦋0⦌) _⦋0⦌) ?_
  refine (SSet.const_comp _ _).symm.trans ((congrArg (· ≫ _) (const_pinPoint x)).trans ?_)
  exact hoPullback.lift_fst (const_comp_vertexLeg x)

/-- The constant pin has the mark of its point. -/
@[simp]
theorem markOf_pinPoint (x : levelPoint Y 0) : markOf (pinnedMark Y) (pinPoint x) = x := by
  refine eq_of_const_eq (K := (discreteSpace (levelPoint Y 0)).obj (op ⦋0⦌)) ?_
  refine (SSet.const_comp _ _).symm.trans ((congrArg (· ≫ _) (const_pinPoint x)).trans ?_)
  exact (hoPullback.lift_snd_assoc (const_comp_vertexLeg x) _).trans (vertexPower.lift_π _ _)

/-- Constant pins are natural in the space. -/
theorem mapPoint_pinnedMap_pinPoint (φ : Y ⟶ Y') (x : levelPoint Y 0) :
    mapPoint (pinnedMap φ) (pinPoint x) = pinPoint (mapPoint φ x) := by
  refine eq_of_const_eq (K := (pinned Y' _⦋0⦌) _⦋0⦌) ?_
  refine (SSet.const_comp _ _).symm.trans ((congrArg (· ≫ _) (const_pinPoint x)).trans ?_)
  rw [const_pinPoint]
  refine Eq.trans (hoPullback.lift_map (const_comp_vertexLeg x)
    ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) _ _
    (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌)) (vertexLeg_naturality φ))
    (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌)) (markLeg_naturality φ))) ?_
  refine (hoPullback.lift_congr _ ?_ ?_).trans rfl
  · exact SSet.const_comp _ _
  · refine vertexPower.hom_ext fun v => ?_
    obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine (Category.assoc _ _ _).trans ?_
    change _ ≫ (vertexPower.obj (op ⦋0⦌)).map _ ≫ _ = _
    rw [vertexPower.map_π, ← Category.assoc, vertexPower.lift_π, vertexPower.lift_π,
      SSet.const_comp]
    rfl

section Level

variable {n n' : ℕ}

/-- The vertices of a point of a level have pins with constant paths. -/
theorem exists_pinAt (x : levelPoint Y n) : ∃ p : levelPoint (pinned Y) n,
    mapPoint (pinnedι Y) p = x ∧ ∀ v : Fin (n + 1),
      levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) p =
        pinPoint (levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) x) := by
  obtain ⟨φ, h, hv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋n⦌) (b := op ⦋0⦌) (SSet.const x)
    (fun v => (SSet.const (pinPoint (levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) x)) : Δ[0] ⟶ _))
    fun v => by
      rw [SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const (mapPoint_pinnedι_pinPoint _)
  obtain ⟨p, rfl⟩ : ∃ p, φ = SSet.const p := ⟨_, eq_const_yonedaEquiv _⟩
  exact ⟨p, eq_of_const_eq ((SSet.const_comp _ _).symm.trans h),
    fun v => eq_of_const_eq ((SSet.const_comp _ _).symm.trans (hv v))⟩

/-- A point of a level with the constant pins at its vertices. -/
def pinAt (x : levelPoint Y n) : levelPoint (pinned Y) n :=
  (exists_pinAt x).choose

/-- It lies over the point. -/
theorem mapPoint_pinnedι_pinAt (x : levelPoint Y n) : mapPoint (pinnedι Y) (pinAt x) = x :=
  (exists_pinAt x).choose_spec.1

/-- Its vertices are the constant pins. -/
theorem levelMap_const_pinAt (x : levelPoint Y n) (v : Fin (n + 1)) :
    levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) (pinAt x) =
      pinPoint (levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) x) :=
  (exists_pinAt x).choose_spec.2 v

/-- Constant pins are natural in the simplicial operators. -/
theorem levelMap_pinAt (θ : ⦋n'⦌ ⟶ ⦋n⦌) (x : levelPoint Y n) :
    levelMap θ (pinAt x) = pinAt (levelMap θ x) := by
  refine pinned_point_ext ?_ fun v => ?_
  · rw [← levelMap_mapPoint, mapPoint_pinnedι_pinAt, mapPoint_pinnedι_pinAt]
  · have e : SimplexCategory.const ⦋0⦌ ⦋n'⦌ v ≫ θ =
        SimplexCategory.const ⦋0⦌ ⦋n⦌ (θ.toOrderHom v) := SimplexCategory.const_comp _ _ _
    rw [levelMap_const_pinAt, IsPinned.levelMap_levelMap e, IsPinned.levelMap_levelMap e,
      levelMap_const_pinAt]

/-- Constant pins are natural in the space, at every level. -/
theorem mapPoint_pinnedMap_pinAt (φ : Y ⟶ Y') (x : levelPoint Y n) :
    mapPoint (pinnedMap φ) (pinAt x) = pinAt (mapPoint φ x) := by
  refine pinned_point_ext ?_ fun v => ?_
  · have := congrArg (fun k => ((k.app (op ⦋n⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (pinAt x))
      (pinnedMap_comp_pinnedι φ)
    refine Eq.trans this ?_
    rw [mapPoint_pinnedι_pinAt]
    exact congrArg (mapPoint φ) (mapPoint_pinnedι_pinAt x)
  · rw [levelMap_const_pinAt, levelMap_mapPoint, levelMap_const_pinAt,
      mapPoint_pinnedMap_pinPoint, levelMap_mapPoint]

end Level

variable {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- The mark of a vertex of a point with constant pins is the vertex. -/
theorem markAt_pinAt {n : ℕ} (x : levelPoint Y n) (v : Fin (n + 1)) :
    markAt (pinnedMark Y) (pinAt x) v = levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) x := by
  rw [markAt, levelMap_const_pinAt, markOf_pinPoint]

section Arrows

variable (hrows hcols)

/-- A point of the objects as an object. -/
abbrev valueObj (x : levelPoint Y 0) : MarkedBicat (isMarked_pinned hrows hcols) :=
  ⟨x⟩

/-- An edge as a 1-morphism between its ends. -/
def valueArr (e : levelPoint Y 1) {x y : levelPoint Y 0} (hx : startOf e = x) (hy : endOf e = y) :
    valueObj hrows hcols x ⟶ valueObj hrows hcols y where
  edge := pinAt e
  start_eq := by rw [startOf, levelMap_pinAt, ← startOf, hx]; exact markOf_pinPoint' _
  end_eq := by rw [endOf, levelMap_pinAt, ← endOf, hy]; exact markOf_pinPoint' _
where
  /-- The mark of a point with constant pins. -/
  markOf_pinPoint' (z : levelPoint Y 0) : markOf (pinnedMark Y) (pinAt z) = z :=
    (congrArg (markOf _) (levelMap_const_self _).symm).trans
      ((markAt_pinAt z 0).trans (levelMap_const_self z))

/-- **A triangle is a composite.** -/
theorem nonempty_valueArr_comp_iso (t : levelPoint Y 2) {x y z : levelPoint Y 0}
    {hx : startOf (edgeOf Y t 0 1) = x} {hy : endOf (edgeOf Y t 0 1) = y}
    {hy' : startOf (edgeOf Y t 1 2) = y} {hz : endOf (edgeOf Y t 1 2) = z}
    {hx' : startOf (edgeOf Y t 0 2) = x} {hz' : endOf (edgeOf Y t 0 2) = z} :
    Nonempty (valueArr hrows hcols (edgeOf Y t 0 2) hx' hz' ≅
      valueArr hrows hcols (edgeOf Y t 0 1) hx hy ≫
        valueArr hrows hcols (edgeOf Y t 1 2) hy' hz) := by
  let h := isMarked_pinned hrows hcols
  have he : ∀ i j : Fin 3, edgeOf (pinned Y) (pinAt t) i j = pinAt (edgeOf Y t i j) :=
    fun i j => levelMap_pinAt _ _
  let α : (⟨edgeOf (pinned Y) (pinAt t) 0 1⟩ : HoPoint (h.isPinned.segal 1)) ≅
      MarkedArr.point (valueArr hrows hcols (edgeOf Y t 0 1) hx hy) :=
    eqToIso (congrArg HoPoint.mk (he 0 1))
  let β : (⟨edgeOf (pinned Y) (pinAt t) 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅
      MarkedArr.point (valueArr hrows hcols (edgeOf Y t 1 2) hy' hz) :=
    eqToIso (congrArg HoPoint.mk (he 1 2))
  have := isIso_bracket (hij := (of_decide_eq_true rfl : (0 : Fin 3) ≤ 1))
    (hjk := (of_decide_eq_true rfl : (1 : Fin 3) ≤ 2)) α.hom β.hom
  exact ⟨isoOfCell (eqToIso (congrArg HoPoint.mk (he 0 2)).symm ≪≫
    asIso (bracket (i := 0) (j := 1) (k := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      α.hom β.hom))⟩

/-- Any pins of a degenerate edge with one mark give an identity. -/
theorem nonempty_iso_id_of_eq_degenerate {a : MarkedBicat (isMarked_pinned hrows hcols)}
    (f : a ⟶ a) (p : levelPoint (pinned Y) 0)
    (hf : f.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) p) : Nonempty (f ≅ 𝟙 a) := by
  let h := isMarked_pinned hrows hcols
  have hp : markAt (pinnedMark Y) p 0 = a.mark := by
    refine (congrArg (markOf _) ?_).trans f.start_eq
    rw [hf]
    exact (IsPinned.levelMap_levelMap (by decide) p).symm
  have e : edgeOf (pinned Y) p 0 0 = f.edge := by
    rw [hf]
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => levelMap θ p) (by decide)
  exact ⟨isoOfCell (eqToIso (congrArg HoPoint.mk e).symm ≪≫
    asIso (unitCell (ω := p) 0 hp))⟩

/-- **A degenerate edge is an identity.** -/
theorem nonempty_valueArr_id_iso (x : levelPoint Y 0)
    {hx : startOf (levelMap (SimplexCategory.σ (0 : Fin 1)) x) = x}
    {hx' : endOf (levelMap (SimplexCategory.σ (0 : Fin 1)) x) = x} :
    Nonempty (valueArr hrows hcols (levelMap (SimplexCategory.σ (0 : Fin 1)) x) hx hx' ≅
      𝟙 (valueObj hrows hcols x)) :=
  nonempty_iso_id_of_eq_degenerate hrows hcols _ (pinAt x) (levelMap_pinAt _ _).symm

/-- **A pinned edge over one in the component of an idle one is invertible.** -/
theorem isInvertible_of_π₀_eq_degenerate {a b : MarkedBicat (isMarked_pinned hrows hcols)}
    (f : a ⟶ b) (x : levelPoint Y 0)
    (hf : SSet.π₀.mk (mapPoint (pinnedι Y) f.edge) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x)) : IsInvertible f :=
  let ⟨g, ⟨i⟩, ⟨j⟩⟩ := exists_inverse_of_π₀_mk_eq_σ hrows hcols f x hf
  ⟨g, ⟨(isoOfCell i).symm⟩, ⟨isoOfCell j⟩⟩

/-- **Other pins of an edge.** A 1-morphism whose image is in the path component of an edge is the
1-morphism of that edge between invertible ones. -/
theorem exists_conj_valueArr (e : levelPoint Y 1) {x y : levelPoint Y 0} (hx : startOf e = x)
    (hy : endOf e = y) {a b : MarkedBicat (isMarked_pinned hrows hcols)} (f : a ⟶ b)
    (hf : SSet.π₀.mk (mapPoint (pinnedι Y) f.edge) = SSet.π₀.mk e) :
    ∃ (j : a ⟶ valueObj hrows hcols x) (k : valueObj hrows hcols y ⟶ b),
      IsInvertible j ∧ IsInvertible k ∧
        Nonempty (f ≅ j ≫ valueArr hrows hcols e hx hy ≫ k) := by
  let h := isMarked_pinned hrows hcols
  have := (hrows (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
  have : HomotopicalAlgebra.Fibration (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)) :=
    fibration_pinnedι_app hrows _ _
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ hf
  obtain ⟨γ', hγ'₁, hγ'⟩ := Canon.exists_lift_edge (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌))
    f.edge 1 γ.edge γ.src_eq
  let p : levelPoint (pinned Y) 1 := ((pinned Y _⦋1⦌) _⦋0⦌).δ 0 γ'
  have hp : SSet.π₀.mk p = SSet.π₀.mk f.edge :=
    (SSet.π₀.sound (SSet.Edge.mk γ' hγ'₁ rfl)).symm
  have hpe : mapPoint (pinnedι Y) p = e :=
    (SSet.δ_naturality_apply _ 0 γ').trans (hγ' ▸ γ.tgt_eq)
  obtain ⟨ip⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := h.isPinned.segal 1) (p := ⟨p⟩)
    (q := ⟨f.edge⟩) hp
  have hLM : mapPoint (pinnedι Y) p = mapPoint (pinnedι Y) (pinAt e) :=
    hpe.trans (mapPoint_pinnedι_pinAt e).symm
  have hm : ∀ {u : Fin 2} {t : ⦋0⦌ ⟶ ⦋1⦌}, SimplexCategory.const ⦋0⦌ ⦋1⦌ u = t →
      markOf (pinnedMark Y) (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ u) p) =
          markOf (pinnedMark Y) (levelMap t f.edge) ∧
        markOf (pinnedMark Y) (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ u) (pinAt e)) =
          levelMap t e := by
    rintro u _ rfl
    exact ⟨IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ hp), markAt_pinAt e u⟩
  obtain ⟨m₀, n₀⟩ := hm (t := SimplexCategory.δ (1 : Fin 2)) (u := 0) (by decide)
  obtain ⟨m₁, n₁⟩ := hm (t := SimplexCategory.δ (0 : Fin 2)) (u := 1) (by decide)
  have hv : ∀ u : Fin 2, mapPoint (pinnedι Y) (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ u) p) =
      mapPoint (pinnedι Y) (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ u) (pinAt e)) := fun u => by
    rw [← levelMap_mapPoint, ← levelMap_mapPoint, hLM]
  obtain ⟨j, j', ⟨i₁⟩, ⟨i₂⟩, hj, -⟩ := exists_equivalence_of_pins (hrows := hrows) (hcols := hcols)
    (a := a) (a' := valueObj hrows hcols x) (hv 0) (m₀.trans f.start_eq) (n₀.trans hx)
  obtain ⟨k', k, ⟨i₃⟩, ⟨i₄⟩, -, hk⟩ := exists_equivalence_of_pins (hrows := hrows) (hcols := hcols)
    (a := b) (a' := valueObj hrows hcols y) (hv 1) (m₁.trans f.end_eq) (n₁.trans hy)
  have : IsIso (eqToHom (congrArg HoPoint.mk (edgeOf_self p)) ≫ ip.hom) := inferInstance
  exact ⟨j, k, ⟨j', ⟨i₁⟩, ⟨i₂⟩⟩, ⟨k', ⟨i₄.symm⟩, ⟨i₃.symm⟩⟩,
    exists_conj_iso (hrows := hrows) (hcols := hcols) hLM (by decide : (0 : Fin 2) ≤ 1) hj hk
      (f := f) (f₀ := valueArr hrows hcols e hx hy)
      (eqToHom (congrArg HoPoint.mk (edgeOf_self p)) ≫ ip.hom)
      (eqToHom (congrArg HoPoint.mk (edgeOf_self (pinAt e))))⟩

end Arrows

end CobordismLow.DimensionTwo.DualPart
