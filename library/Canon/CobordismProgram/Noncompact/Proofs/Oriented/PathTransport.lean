import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Kernel
import Canon.CobordismProgram.CalabiYau
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.HoArrowComposites
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CoherentCorner
import Canon.Lemmas.HigherCat.SegalSpaceInvariance

/-!
# Arrows of paths of objects

In a bisimplicial space with Segal rows the arrows of paths of objects are invertible, natural in
the space and natural in arrows of the rows of its bisimplicial space of paths: an arrow of paths
between two arrows commutes with the arrows of the paths at its ends.

## Main results

* `CobordismProgram.Oriented.map_pathHoArrow`, `isIso_pathHoArrow`
* `CobordismProgram.Oriented.exists_square_pathHoArrow`
* `CobordismProgram.Oriented.edgePoint`, `edgeFlip`: the paths that maps give on an edge.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.Bridge
open CobordismProgram.Noncompact (isComposite_assoc)

noncomputable section

namespace CobordismProgram.Oriented

section Segal

variable {Z : SimplicialObject SSet.{0}}

/-- An invertible arrow divides every arrow with its source. -/
theorem exists_left_quotient (hZ : IsSegalSpace Z) {f w : HoArrow Z} (hf : f.IsIso)
    (h : f.src = w.src) : ∃ g, HoArrow.IsComposite f g w := by
  obtain ⟨v, hv⟩ := hf.1
  obtain ⟨g, hg⟩ := hZ.exists_composite (f := v) (g := w)
    (hv.endpoints.2.2.symm.trans ((HoArrow.tgt_id _).trans h))
  refine ⟨g, (isComposite_assoc hZ hv hg).1 ?_⟩
  rw [h]
  exact hZ.id_composite w

/-- An invertible arrow divides every arrow with its target. -/
theorem exists_right_quotient (hZ : IsSegalSpace Z) {f w : HoArrow Z} (hf : f.IsIso)
    (h : f.tgt = w.tgt) : ∃ g, HoArrow.IsComposite g f w := by
  obtain ⟨v, hv⟩ := hf.2
  obtain ⟨g, hg⟩ := hZ.exists_composite (f := w) (g := v)
    (h.symm.trans ((HoArrow.src_id _).symm.trans hv.endpoints.2.1))
  obtain ⟨w', hw'⟩ := hZ.exists_composite (f := g) (g := f)
    (hg.endpoints.2.2.trans hv.endpoints.1)
  have := (isComposite_assoc hZ hg hv).1 hw'
  rw [h] at this
  obtain rfl := HoArrow.IsComposite.unique hZ this (hZ.composite_id w)
  exact ⟨g, hw'⟩

/-- The second factor of a composite determines the first when it is invertible. -/
theorem left_unique (hZ : IsSegalSpace Z) {a a' f w : HoArrow Z} (hf : f.IsIso)
    (h : HoArrow.IsComposite a f w) (h' : HoArrow.IsComposite a' f w) : a = a' := by
  obtain ⟨v, hv⟩ := hf.1
  obtain ⟨x, hx⟩ := hZ.exists_composite (f := w) (g := v)
    (h.endpoints.2.2.trans hv.endpoints.1)
  have key : ∀ {b : HoArrow Z}, HoArrow.IsComposite b f w → b = x := fun {b} hb ↦ by
    have h₂ := (isComposite_assoc hZ hb hv).1 hx
    rw [← hb.endpoints.1] at h₂
    exact HoArrow.IsComposite.unique hZ (hZ.composite_id b) h₂
  exact (key h).trans (key h').symm

/-- An invertible arrow has an invertible inverse on both sides. -/
theorem exists_inverse (hZ : IsSegalSpace Z) {f : HoArrow Z} (hf : f.IsIso) :
    ∃ g : HoArrow Z, g.IsIso ∧ HoArrow.IsComposite f g (HoArrow.id f.src) ∧
      HoArrow.IsComposite g f (HoArrow.id f.tgt) := by
  obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := hf
  obtain rfl := HoArrow.eq_of_inverse hZ hv hv'
  have hs : v'.src = f.tgt := hv.endpoints.1.symm
  refine ⟨v', ⟨⟨f, ?_⟩, f, ?_⟩, hv, hv'⟩
  · rw [hs]
    exact hv'
  · rw [← hv.endpoints.2.2, HoArrow.tgt_id]
    exact hv

/-- A square with two invertible sides gives the square of their inverses. -/
theorem exists_square_inverse (hZ : IsSegalSpace Z) {v v' p p' q q' w : HoArrow Z}
    (h : HoArrow.IsComposite v q w) (h' : HoArrow.IsComposite p v' w)
    (hp : HoArrow.IsComposite p' p (HoArrow.id p.tgt))
    (hq : HoArrow.IsComposite q q' (HoArrow.id q.src)) :
    ∃ x, HoArrow.IsComposite v' q' x ∧ HoArrow.IsComposite p' v x := by
  obtain ⟨x, hx⟩ := hZ.exists_composite (f := v') (g := q')
    ((h'.endpoints.2.2.symm.trans h.endpoints.2.2).trans hq.endpoints.1)
  obtain ⟨y, hy⟩ := hZ.exists_composite (f := w) (g := q')
    (h.endpoints.2.2.trans hq.endpoints.1)
  have hy' : y = v := by
    refine (HoArrow.IsComposite.unique hZ ?_ (hZ.composite_id v))
    rw [h.endpoints.1]
    exact (isComposite_assoc hZ h hq).1 hy
  subst hy'
  refine ⟨x, hx, (isComposite_assoc hZ hp ((isComposite_assoc hZ h' hx).1 hy)).1 ?_⟩
  rw [h'.endpoints.1, ← hx.endpoints.2.1]
  exact hZ.id_composite x

end Segal

/-- The arrow of a constant path is an identity. -/
theorem pathHoArrow_const (S : SimplicialObject SSet.{0}) (x : (S _⦋0⦌) _⦋0⦌) :
    pathHoArrow S (SSet.const x) = HoArrow.id x := by
  rw [pathHoArrow_eq, HigherCat.pathArrow_const, HoArrow.map_id_arrow,
    constMap_app_zero_apply]

/-- A map of simplicial spaces takes the arrow of a path to the arrow of its image. -/
theorem map_pathHoArrow {S S' : SimplicialObject SSet.{0}} (φ : S ⟶ S') (γ : Δ[1] ⟶ S _⦋0⦌) :
    (pathHoArrow S γ).map φ = pathHoArrow S' (γ ≫ φ.app (op ⦋0⦌)) := by
  rw [pathHoArrow_eq, pathHoArrow_eq, HoArrow.map_map, ← constMap_naturality, ← HoArrow.map_map,
    pathArrow_map]

/-- The arrow of a path is invertible. -/
theorem isIso_pathHoArrow {S : SimplicialObject SSet.{0}} (hS : IsSegalSpace S)
    (γ : Δ[1] ⟶ S _⦋0⦌) : (pathHoArrow S γ).IsIso :=
  pathHoArrow_eq S γ ▸ isIso_map_pathArrow hS γ

section Bisimplicial

variable (Y : SimplicialObject (SimplicialObject SSet.{0}))

/-- Constant paths, as a map of bisimplicial spaces. -/
def constPaths : Y ⟶ pathBisimplicial Y where
  app a :=
    { app := fun b ↦ pathSpace.const ((Y.obj a).obj b)
      naturality := fun _ _ θ ↦ (pathSpace.const_map ((Y.obj a).map θ)).symm }
  naturality _ _ θ := NatTrans.ext (funext fun b ↦ (pathSpace.const_map ((Y.map θ).app b)).symm)

/-- A constant path has its point at both ends. -/
theorem constPaths_ev (i : Fin 2) : constPaths Y ≫ pathBisimplicial.ev Y i = 𝟙 Y :=
  NatTrans.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦ pathSpace.const_ev _ i))

variable (a : SimplexCategoryᵒᵖ) (hY : ∀ b, IsSegalSpace (Y.obj b))

include hY in
/-- The rows of paths are Segal spaces. -/
theorem isSegalSpace_pathBisimplicial : IsSegalSpace ((pathBisimplicial Y).obj a) := by
  have k : ∀ m : ℕ, SSet.KanComplex (((pathBisimplicial Y).obj a).obj (op ⦋m⦌)) := fun m ↦ by
    have := (hY a).1 m
    exact kanComplex_pathSpace _
  exact (isSegalSpace_iff_of_isWeakEquivalence ((pathBisimplicial.ev Y 0).app a)
    (fun _ ↦ isWeakEquivalence_pathSpace_ev _ 0) k (hY a).1).2 (hY a)

/-- The family of paths from a path to the constant path at its end. -/
abbrev pathToEnd (p : (((pathBisimplicial Y).obj a).obj (op ⦋0⦌)) _⦋0⦌) :
    Δ[1] ⟶ ((pathBisimplicial Y).obj a).obj (op ⦋0⦌) :=
  MonoidalClosed.curry (intervalMax ≫ pathMap p)

variable {Y a}

/-- The end of a path. -/
theorem ev_eq_yonedaEquiv (p : (((pathBisimplicial Y).obj a).obj (op ⦋0⦌)) _⦋0⦌) (i : Fin 2) :
    (((pathBisimplicial.ev Y i).app a).app (op ⦋0⦌)).app (op ⦋0⦌) p =
      SSet.yonedaEquiv (intervalVertex i ≫ pathMap p) := by
  rw [← pathSpace.ofHom_ev, pathSpace.ofHom]
  unfold pathMap
  rw [← Category.assoc (fst _ _) (lift _ _), show fst Δ[1] Δ[0] ≫ lift (𝟙 Δ[1])
      (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) = 𝟙 _ from
      CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
    Category.id_comp, MonoidalClosed.curry_uncurry, SSet.yonedaEquiv_comp]
  rfl

/-- Evaluating the family of paths to the end at the start gives the path. -/
theorem pathToEnd_ev_zero (p : (((pathBisimplicial Y).obj a).obj (op ⦋0⦌)) _⦋0⦌) :
    pathToEnd Y a p ≫ ((pathBisimplicial.ev Y 0).app a).app (op ⦋0⦌) = pathMap p := by
  refine (pathSpace.comp_ev _ _).trans ?_
  rw [MonoidalClosed.uncurry_curry, pathSpace.incl,
    reassoc_of% lift_const_zero_id_intervalMax]

/-- Evaluating the family of paths to the end at the end gives the constant path. -/
theorem pathToEnd_ev_one (p : (((pathBisimplicial Y).obj a).obj (op ⦋0⦌)) _⦋0⦌) :
    pathToEnd Y a p ≫ ((pathBisimplicial.ev Y 1).app a).app (op ⦋0⦌) =
      SSet.const ((((pathBisimplicial.ev Y 1).app a).app (op ⦋0⦌)).app (op ⦋0⦌) p) := by
  rw [ev_eq_yonedaEquiv]
  refine (pathSpace.comp_ev _ _).trans ?_
  rw [MonoidalClosed.uncurry_curry, pathSpace.incl,
    reassoc_of% lift_const_one_id_intervalMax, eq_const_yonedaEquiv (intervalVertex 1 ≫ pathMap p),
    SSet.yonedaEquiv_const]
  conv_lhs => rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
    (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)), Category.assoc]
  rw [show (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ pathMap p =
    intervalVertex 1 ≫ pathMap p from rfl, eq_const_yonedaEquiv (intervalVertex 1 ≫ pathMap p),
    SSet.comp_const, SSet.yonedaEquiv_const]

/-- The family of paths to the end runs from the path. -/
theorem src_pathToEnd (p : (((pathBisimplicial Y).obj a).obj (op ⦋0⦌)) _⦋0⦌) :
    (pathHoArrow _ (pathToEnd Y a p)).src = p := by
  change SSet.yonedaEquiv (intervalVertex 0 ≫ pathToEnd Y a p) = p
  erw [pathSpace.vertex_zero_comp_curry_intervalMax]
  unfold pathSpace.ofHom pathMap
  rw [← Category.assoc (fst _ _) (lift _ _), show fst Δ[1] Δ[0] ≫ lift (𝟙 Δ[1])
      (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) = 𝟙 _ from
      CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
    Category.id_comp, MonoidalClosed.curry_uncurry]
  exact SSet.yonedaEquiv.apply_symm_apply p

/-- The family of paths to the end runs to the constant path at the end. -/
theorem tgt_pathToEnd (p : (((pathBisimplicial Y).obj a).obj (op ⦋0⦌)) _⦋0⦌) :
    (pathHoArrow _ (pathToEnd Y a p)).tgt = (((constPaths Y).app a).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((((pathBisimplicial.ev Y 1).app a).app (op ⦋0⦌)).app (op ⦋0⦌) p) := by
  change SSet.yonedaEquiv (intervalVertex 1 ≫ pathToEnd Y a p) = _
  erw [pathSpace.vertex_one_comp_curry_intervalMax]
  exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (ev_eq_yonedaEquiv p 1).symm)

include hY in
/-- **An arrow of paths commutes with the arrows of the paths at its ends.** -/
theorem exists_square_pathHoArrow (u : HoArrow ((pathBisimplicial Y).obj a)) :
    ∃ w, HoArrow.IsComposite (u.map ((pathBisimplicial.ev Y 0).app a))
        (pathHoArrow (Y.obj a) (pathMap u.tgt)) w ∧
      HoArrow.IsComposite (pathHoArrow (Y.obj a) (pathMap u.src))
        (u.map ((pathBisimplicial.ev Y 1).app a)) w := by
  have hP := isSegalSpace_pathBisimplicial Y a hY
  let e := fun i ↦ (pathBisimplicial.ev Y i).app a
  obtain ⟨w, hw⟩ := hP.exists_composite (f := u) (g := pathHoArrow _ (pathToEnd Y a u.tgt))
    (src_pathToEnd u.tgt).symm
  obtain ⟨g, hg⟩ := exists_left_quotient hP (isIso_pathHoArrow hP (pathToEnd Y a u.src)) (w := w)
    ((src_pathToEnd u.src).trans hw.endpoints.2.1.symm)
  have hc : ∀ b, IsWeakEquivalence (((constPaths Y).app a).app b) :=
    fun _ ↦ isWeakEquivalence_pathSpace_const _
  obtain ⟨h, -, -, rfl⟩ := HoArrow.exists_lift ((constPaths Y).app a)
    (fun m ↦ (hY a).1 m.unop.len) (fun m ↦ hP.1 m.unop.len) hc g
    (hg.endpoints.1.symm.trans (tgt_pathToEnd u.src))
    (hg.endpoints.2.2.symm.trans (hw.endpoints.2.2.trans (tgt_pathToEnd u.tgt)))
  have hh : ∀ i, (h.map ((constPaths Y).app a)).map (e i) = h := fun i ↦ by
    rw [HoArrow.map_map]
    exact (congrArg (fun k ↦ h.map (NatTrans.app k a)) (constPaths_ev Y i)).trans
      (HoPoint.map_id_arrow_eq h)
  have w₀ := hw.map (e 0)
  have g₀ := hg.map (e 0)
  have w₁ := hw.map (e 1)
  have g₁ := hg.map (e 1)
  simp only [hh, map_pathHoArrow, e, pathToEnd_ev_zero, pathToEnd_ev_one, pathHoArrow_const]
    at w₀ g₀ w₁ g₁
  refine ⟨_, w₀, ?_⟩
  have e₁ : u.map ((pathBisimplicial.ev Y 1).app a) = w.map ((pathBisimplicial.ev Y 1).app a) := by
    refine HoArrow.IsComposite.unique (hY a) ?_ w₁
    have := (hY a).composite_id (u.map ((pathBisimplicial.ev Y 1).app a))
    rwa [HoArrow.tgt_map] at this
  have e₂ : h = w.map ((pathBisimplicial.ev Y 1).app a) := by
    refine HoArrow.IsComposite.unique (hY a) ?_ g₁
    have := (hY a).id_composite h
    rwa [← g₁.endpoints.1] at this
  rw [e₁, ← e₂]
  exact g₀

end Bisimplicial

section Edge

variable {L Z : SSet.{0}} (γ : Δ[1] ⟶ L)

/-- The start or end of an edge. -/
abbrev edgeEnd (i : Fin 2) : L _⦋0⦌ :=
  SSet.yonedaEquiv (intervalVertex i ≫ γ)

/-- The point of a path space that a map gives on an edge. -/
def edgePoint (g : L ⟶ Z) : (pathSpace Z) _⦋0⦌ :=
  SSet.yonedaEquiv (pathSpace.ofHom (γ ≫ g))

/-- The ends of the path on an edge are the values at its ends. -/
theorem ev_edgePoint (g : L ⟶ Z) (i : Fin 2) :
    (pathSpace.ev Z i).app _ (edgePoint γ g) = g.app _ (edgeEnd γ i) := by
  rw [edgePoint, ← SSet.yonedaEquiv_comp, pathSpace.ofHom_ev, ← Category.assoc,
    SSet.yonedaEquiv_comp]

/-- A map takes the path on an edge to the path of the composite. -/
theorem map_edgePoint {Z' : SSet.{0}} (g : L ⟶ Z) (θ : Z ⟶ Z') :
    ((ihom Δ[1]).map θ).app _ (edgePoint γ g) = edgePoint γ (g ≫ θ) := by
  rw [edgePoint, edgePoint, ← SSet.yonedaEquiv_comp, pathSpace.ofHom_map, Category.assoc]

/-- A map of spaces takes the map of a path to the map of its image. -/
theorem pathMap_map {Z' : SSet.{0}} (p : (pathSpace Z) _⦋0⦌) (θ : Z ⟶ Z') :
    pathMap (((ihom Δ[1]).map θ).app _ p) = pathMap p ≫ θ := by
  obtain ⟨f, rfl⟩ := SSet.yonedaEquiv.surjective p
  rw [← SSet.yonedaEquiv_comp, pathMap, pathMap, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    MonoidalClosed.uncurry_natural_right, Category.assoc]

/-- A path of paths on an edge, as a path of points of the space of paths on the edge. -/
def edgeFlip (g : L ⟶ pathSpace Z) : Δ[1] ⟶ pathSpace Z :=
  MonoidalClosed.curry ((β_ _ _).hom ≫ MonoidalClosed.uncurry (γ ≫ g))

/-- The ends of the flipped path of paths are the paths at the ends of the edge. -/
theorem edgeFlip_ev (g : L ⟶ pathSpace Z) (i : Fin 2) :
    edgeFlip γ g ≫ pathSpace.ev Z i = pathMap (g.app _ (edgeEnd γ i)) := by
  rw [pathSpace.comp_ev, edgeFlip, MonoidalClosed.uncurry_curry, pathMap,
    show g.app _ (edgeEnd γ i) = SSet.yonedaEquiv ((intervalVertex i ≫ γ) ≫ g) from
      (SSet.yonedaEquiv_comp _ _).symm,
    Equiv.symm_apply_apply, Category.assoc, MonoidalClosed.uncurry_natural_left (intervalVertex i)]
  simp only [← Category.assoc]
  refine congrArg (· ≫ MonoidalClosed.uncurry (γ ≫ g)) ?_
  ext : 1 <;> simp [pathSpace.incl, SSet.comp_const]

/-- The flipped path of paths runs along the ends of the paths. -/
theorem intervalVertex_edgeFlip (g : L ⟶ pathSpace Z) (r : Fin 2) :
    SSet.yonedaEquiv (intervalVertex r ≫ edgeFlip γ g) =
      edgePoint γ (g ≫ pathSpace.ev Z r) := by
  rw [edgePoint, ← Category.assoc, pathSpace.comp_ev, edgeFlip, pathSpace.ofHom,
    ← MonoidalClosed.curry_natural_left]
  refine congrArg (fun f ↦ SSet.yonedaEquiv (MonoidalClosed.curry f)) ?_
  simp only [← Category.assoc]
  congr 1

end Edge

end CobordismProgram.Oriented

end
