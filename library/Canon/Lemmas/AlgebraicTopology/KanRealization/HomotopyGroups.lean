/-
The homotopy groups of the realisation of a Kan complex.
-/
import Canon.AlgebraicTopology.BasedRealization
import Canon.Lemmas.AlgebraicTopology.KanRealization.Approximation
import Canon.Lemmas.AlgebraicTopology.KanRealization.SimplexCube
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# The homotopy groups of the realisation of a Kan complex from its spheres

A sphere at a vertex `v` is a simplex all of whose faces are degenerate at `v`. Its class in the
homotopy group is its characteristic map on the cube. Every class comes from a sphere and a sphere
with trivial class bounds.

* `SSet.subsingleton_pi_of_forall_sphere`: one sphere in dimension `n + 1`, trivial `π_{n+1}`.
* `SSet.nonempty_pi_mulEquiv`: a group onto which the spheres map compatibly with the simplices of
  the next dimension, with the bounding spheres as kernel, is the homotopy group.
* `SSet.pathConnectedSpace_toTop`: connectedness from edges at one vertex.
-/

noncomputable section

universe u u'

open CategoryTheory Simplicial Opposite SimplexCube
open scoped unitInterval Topology

namespace SSet

variable {X : SSet.{u}} (v : X _⦋0⦌)

/-- The `n`-simplex degenerate at a vertex. -/
def constSimplex (n : ℕ) : X _⦋n⦌ :=
  X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op v

@[simp]
theorem map_constSimplex {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    X.map f.op (constSimplex v n) = constSimplex v m := by
  rw [constSimplex, constSimplex, ← Functor.map_comp_apply, ← op_comp]
  exact congrArg (fun g : ⦋m⦌ ⟶ ⦋0⦌ => X.map g.op v) (Subsingleton.elim _ _)

@[simp]
theorem δ_constSimplex {n : ℕ} (i : Fin (n + 2)) :
    X.δ i (constSimplex v (n + 1)) = constSimplex v n :=
  map_constSimplex v (SimplexCategory.δ i)

/-- A simplex all of whose faces are degenerate at the vertex. -/
def IsSphere {n : ℕ} (s : X _⦋n + 1⦌) : Prop :=
  ∀ i, X.δ i s = constSimplex v n

theorem isSphere_constSimplex (n : ℕ) : IsSphere v (constSimplex v (n + 1)) :=
  fun i => δ_constSimplex v i

variable {v}

theorem IsSphere.map_eq {n : ℕ} {s : X _⦋n + 1⦌} (hs : IsSphere v s) {m : ℕ}
    (f : ⦋m⦌ ⟶ ⦋n + 1⦌) (hf : ¬ Function.Surjective f) : X.map f.op s = constSimplex v m := by
  obtain ⟨i, g, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective f hf
  rw [op_comp, Functor.map_comp_apply, show X.map (SimplexCategory.δ i).op s = constSimplex v n
    from hs i, map_constSimplex]

variable (v)

theorem simplexMap_constSimplex {n : ℕ} (t : _root_.stdSimplex ℝ (Fin (n + 1))) :
    simplexMap (constSimplex v n) t = realizationPoint v := by
  rw [constSimplex, simplexMap_map, simplexMap_apply]
  exact congrArg _ (Subsingleton.elim _ _)

theorem simplexMap_succAbove {n : ℕ} (y : X _⦋n + 1⦌) (i : Fin (n + 2))
    (t : _root_.stdSimplex ℝ (Fin (n + 1))) :
    simplexMap y (_root_.stdSimplex.map i.succAbove t) = simplexMap (X.δ i y) t :=
  (simplexMap_map (SimplexCategory.δ i) y t).symm

variable {v}

/-- A point with a vanishing coordinate on a face degenerate at the vertex goes to the vertex. -/
theorem simplexMap_eq_realizationPoint {n : ℕ} {y : X _⦋n + 1⦌} {i : Fin (n + 2)}
    (hy : X.δ i y = constSimplex v n) {t : _root_.stdSimplex ℝ (Fin (n + 2))} (ht : t i = 0) :
    simplexMap y t = realizationPoint v := by
  obtain ⟨x, rfl⟩ := exists_map_succAbove_eq i t ht
  rw [simplexMap_succAbove, hy, simplexMap_constSimplex]

theorem IsSphere.simplexMap_eq {n : ℕ} {s : X _⦋n + 1⦌} (hs : IsSphere v s)
    {t : _root_.stdSimplex ℝ (Fin (n + 2))} (ht : ∃ i, t i = 0) :
    simplexMap s t = realizationPoint v :=
  ht.elim fun i hi => simplexMap_eq_realizationPoint (hs i) hi

/-- The generalised loop of a sphere. -/
def sphereLoop {n : ℕ} {s : X _⦋n + 1⦌} (hs : IsSphere v s) :
    GenLoop (Fin (n + 1)) (SSet.toTop.obj X) (realizationPoint v) :=
  ⟨(simplexMap s).comp (cubeSimplex (n + 1)),
    fun _ hc => hs.simplexMap_eq (exists_cubeSimplex_eq_zero hc)⟩

theorem sphereLoop_apply {n : ℕ} {s : X _⦋n + 1⦌} (hs : IsSphere v s) (c : I^(Fin (n + 1))) :
    sphereLoop hs c = simplexMap s (cubeSimplex (n + 1) c) :=
  rfl

/-- The class of a sphere in the homotopy group. -/
def sphereClass {n : ℕ} (s : {s : X _⦋n + 1⦌ // IsSphere v s}) :
    π_ (n + 1) (SSet.toTop.obj X) (realizationPoint v) :=
  Quotient.mk _ (sphereLoop s.2)

theorem sphereClass_constSimplex (n : ℕ) :
    sphereClass ⟨_, isSphere_constSimplex v n⟩ = 1 := by
  rw [HomotopyGroup.one_def]
  exact congrArg _ (GenLoop.ext _ _ fun c => simplexMap_constSimplex v _)

/-- A point on two faces of a simplex whose last three faces are spheres, or on an early face,
goes to the vertex. -/
theorem simplexMap_prism_eq_of_natAdd {n : ℕ} {y : X _⦋n + 2⦌}
    (hlast : ∀ k : Fin 3, IsSphere v (X.δ (Fin.natAdd n k : Fin (n + 3)) y))
    {t : _root_.stdSimplex ℝ (Fin (n + 3))} {k l : Fin 3} (hkl : k ≠ l)
    (hk : t (Fin.natAdd n k) = 0) (hl : t (Fin.natAdd n l) = 0) :
    simplexMap y t = realizationPoint v := by
  obtain ⟨x, rfl⟩ := exists_map_succAbove_eq _ t hk
  rw [simplexMap_succAbove]
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq
    (show (Fin.natAdd n l : Fin (n + 3)) ≠ Fin.natAdd n k from fun h =>
      hkl ((Fin.ext_iff.2 (by simpa using congrArg Fin.val h)).symm))
  rw [← hj, map_succAbove_succAbove] at hl
  exact (hlast k).simplexMap_eq ⟨j, hl⟩

/-- The convex combination of two points of a simplex. -/
def segmentMap {m : ℕ} : C(I × (_root_.stdSimplex ℝ (Fin m) × _root_.stdSimplex ℝ (Fin m)),
    _root_.stdSimplex ℝ (Fin m)) where
  toFun p := ⟨(1 - (p.1 : ℝ)) • (p.2.1 : Fin m → ℝ) + (p.1 : ℝ) • (p.2.2 : Fin m → ℝ),
    convex_stdSimplex ℝ (Fin m) p.2.1.2 p.2.2.2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

theorem segmentMap_apply {m : ℕ}
    (p : I × (_root_.stdSimplex ℝ (Fin m) × _root_.stdSimplex ℝ (Fin m))) (i : Fin m) :
    segmentMap p i = (1 - (p.1 : ℝ)) * p.2.1 i + (p.1 : ℝ) * p.2.2 i :=
  rfl

/-- Paths with common vertices as ends in the triangle give homotopic loops. -/
theorem homotopic_of_prism {n : ℕ} {y : X _⦋n + 2⦌}
    (hfirst : ∀ i : Fin (n + 3), (i : ℕ) < n → X.δ i y = constSimplex v (n + 1))
    (hlast : ∀ k : Fin 3, IsSphere v (X.δ (Fin.natAdd n k : Fin (n + 3)) y)) {a b : Fin 3}
    (P L : _root_.Path (X := _root_.stdSimplex ℝ (Fin 3)) (_root_.stdSimplex.vertex a)
      (_root_.stdSimplex.vertex b))
    {f g : GenLoop (Fin (n + 1)) (SSet.toTop.obj X) (realizationPoint v)}
    (hf : ∀ c, f c = simplexMap y (prismSimplex n (Fin.init c, P (c (Fin.last n)))))
    (hg : ∀ c, g c = simplexMap y (prismSimplex n (Fin.init c, L (c (Fin.last n))))) :
    GenLoop.Homotopic f g := by
  have vert : ∀ (a : Fin 3) (c : I^(Fin n)),
      simplexMap y (prismSimplex n (c, _root_.stdSimplex.vertex a)) = realizationPoint v := by
    intro a c
    obtain ⟨k, hk, l, hl, hkl⟩ : ∃ k, k ≠ a ∧ ∃ l, l ≠ a ∧ k ≠ l := by decide +revert
    exact simplexMap_prism_eq_of_natAdd hlast hkl
      (prismSimplex_natAdd_eq_zero c (Pi.single_eq_of_ne hk _))
      (prismSimplex_natAdd_eq_zero c (Pi.single_eq_of_ne hl _))
  let H : C(I × (I^(Fin (n + 1))), SSet.toTop.obj X) :=
    (simplexMap y).comp ((prismSimplex n).comp
      ⟨fun p => (Fin.init p.2, segmentMap (p.1, (P (p.2 (Fin.last n)), L (p.2 (Fin.last n))))),
        (continuous_pi fun j => (continuous_apply j.castSucc).comp continuous_snd).prodMk
          (segmentMap.continuous.comp (continuous_fst.prodMk
            ((P.continuous.comp ((continuous_apply (A := fun _ => I) (Fin.last n)).comp
              continuous_snd)).prodMk
              (L.continuous.comp ((continuous_apply (A := fun _ => I) (Fin.last n)).comp
                continuous_snd)))))⟩)
  refine ⟨⟨⟨H, fun c => ?_, fun c => ?_⟩, fun τ c hc => ?_⟩⟩
  · refine Eq.trans ?_ (hf c).symm
    refine congrArg (fun b => simplexMap y (prismSimplex n (Fin.init c, b))) ?_
    exact _root_.stdSimplex.ext (funext fun i => by simp [segmentMap_apply])
  · refine Eq.trans ?_ (hg c).symm
    refine congrArg (fun b => simplexMap y (prismSimplex n (Fin.init c, b))) ?_
    exact _root_.stdSimplex.ext (funext fun i => by simp [segmentMap_apply])
  · change simplexMap y (prismSimplex n (Fin.init c,
      segmentMap (τ, (P (c (Fin.last n)), L (c (Fin.last n)))))) = f c
    rw [GenLoop.boundary f c hc]
    obtain ⟨i, hi⟩ := hc
    revert hi
    refine Fin.lastCases (fun hi => ?_) (fun j hj => ?_) i
    · rcases hi with hi | hi
      · rw [hi, P.source, L.source]
        refine Eq.trans (congrArg (fun b => simplexMap y (prismSimplex n (Fin.init c, b))) ?_)
          (vert a (Fin.init c))
        exact _root_.stdSimplex.ext (funext fun i => by rw [segmentMap_apply]; ring)
      · rw [hi, P.target, L.target]
        refine Eq.trans (congrArg (fun b => simplexMap y (prismSimplex n (Fin.init c, b))) ?_)
          (vert b (Fin.init c))
        exact _root_.stdSimplex.ext (funext fun i => by rw [segmentMap_apply]; ring)
    · rcases prismSimplex_eq_zero_of_mem_boundary
          (segmentMap (τ, (P (c (Fin.last n)), L (c (Fin.last n)))))
          (show Fin.init c ∈ Cube.boundary (Fin n) from ⟨j, hj⟩) with ⟨l, hl, hl'⟩ | hall
      · exact simplexMap_eq_realizationPoint (hfirst l hl) hl'
      · exact simplexMap_prism_eq_of_natAdd hlast (k := 0) (l := 1) (by decide) (hall 0) (hall 1)

/-- An edge of the triangle as a path. -/
def sidePath (k : Fin 3) : _root_.Path (X := _root_.stdSimplex ℝ (Fin 3))
    (_root_.stdSimplex.vertex (k.succAbove 0)) (_root_.stdSimplex.vertex (k.succAbove 1)) where
  toFun t := _root_.stdSimplex.map k.succAbove (cubeSimplex 1 fun _ => t)
  continuous_toFun := (_root_.stdSimplex.continuous_map _).comp
    ((cubeSimplex 1).continuous.comp (continuous_pi fun _ => continuous_id))
  source' := by
    rw [← _root_.stdSimplex.map_vertex]
    congr 1
    refine _root_.stdSimplex.ext (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [cubeSimplex_succ]
  target' := by
    rw [← _root_.stdSimplex.map_vertex]
    congr 1
    refine _root_.stdSimplex.ext (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [cubeSimplex_succ]
    · obtain rfl := Fin.eq_zero j
      rw [cubeSimplex_succ, coneFirst_succ, _root_.stdSimplex.eq_one_of_unique (X := Fin 1) _ 0]
      simp

theorem sphereLoop_δ_natAdd {n : ℕ} {y : X _⦋n + 2⦌} (k : Fin 3)
    (h : IsSphere v (X.δ (Fin.natAdd n k : Fin (n + 3)) y)) (c : I^(Fin (n + 1))) :
    sphereLoop h c = simplexMap y (prismSimplex n (Fin.init c, sidePath k (c (Fin.last n)))) := by
  rw [sphereLoop_apply, ← simplexMap_succAbove]
  refine congrArg _ ?_
  rw [show sidePath k (c (Fin.last n)) =
    _root_.stdSimplex.map k.succAbove (cubeSimplex 1 fun _ => c (Fin.last n)) from rfl,
    prismSimplex_map_succAbove, Fin.snoc_init_self]

/-- The product of the classes of two faces of a simplex is the class of the third. -/
theorem sphereClass_mul {n : ℕ} {y : X _⦋n + 2⦌}
    (hfirst : ∀ i : Fin (n + 3), (i : ℕ) < n → X.δ i y = constSimplex v (n + 1))
    (hlast : ∀ k : Fin 3, IsSphere v (X.δ (Fin.natAdd n k : Fin (n + 3)) y)) :
    sphereClass ⟨_, hlast 0⟩ * sphereClass ⟨_, hlast 2⟩ = sphereClass ⟨_, hlast 1⟩ := by
  refine (HomotopyGroup.mul_spec (i := Fin.last n)).trans (Quotient.sound ?_)
  refine homotopic_of_prism hfirst hlast (a := 0) (b := 2)
    (((sidePath 2).cast (y' := _root_.stdSimplex.vertex 1) (congrArg _ rfl) (congrArg _ rfl)).trans
      ((sidePath 0).cast (x' := _root_.stdSimplex.vertex 1) (congrArg _ rfl) (congrArg _ rfl)))
    ((sidePath 1).cast (congrArg _ rfl) (congrArg _ rfl)) (fun c => ?_) fun c => ?_
  · change (if _ then _ else _ : SSet.toTop.obj X) = _
    refine Eq.trans ?_ (congrArg (fun b => simplexMap y (prismSimplex n (Fin.init c, b)))
      (Path.trans_apply _ _ _)).symm
    split_ifs with h <;>
      · rw [sphereLoop_δ_natAdd, Fin.init_update_last, Function.update_self]
        exact congrArg (fun t => simplexMap y (prismSimplex n (Fin.init c, sidePath _ t)))
          (Set.projIcc_of_mem _ _)
  · exact sphereLoop_δ_natAdd 1 (hlast 1) c

/-- The map of the boundary of a simplex that is a given simplex on the last face and the vertex on
the other faces. -/
def boundaryHom {n : ℕ} {s : X _⦋n⦌}
    (hs : ∀ {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌), ¬ Function.Surjective f → X.map f.op s = constSimplex v m) :
    (∂Δ[n + 1] : SSet) ⟶ X where
  app m := ↾fun θ =>
    if ∀ x, stdSimplex.objEquiv θ.1 x ≠ Fin.last (n + 1) then
      X.map (stdSimplex.objEquiv θ.1 ≫ SimplexCategory.σ (Fin.last n)).op s
    else constSimplex v m.unop.len
  naturality m m' g := by
    ext ⟨θ, hθ⟩
    obtain ⟨g, rfl⟩ : ∃ g' : m'.unop ⟶ m.unop, g'.op = g := ⟨g.unop, rfl⟩
    change (if ∀ x, (g ≫ stdSimplex.objEquiv θ) x ≠ Fin.last (n + 1) then
        X.map ((g ≫ stdSimplex.objEquiv θ) ≫ SimplexCategory.σ (Fin.last n)).op s
      else constSimplex v m'.unop.len) = X.map g.op
        (if ∀ x, stdSimplex.objEquiv θ x ≠ Fin.last (n + 1)
        then X.map (stdSimplex.objEquiv θ ≫ SimplexCategory.σ (Fin.last n)).op s
        else constSimplex v m.unop.len)
    by_cases h : ∀ x, stdSimplex.objEquiv θ x ≠ Fin.last (n + 1)
    · have h'' : ∀ x, (g ≫ stdSimplex.objEquiv θ) x ≠ Fin.last (n + 1) := fun x => h (g x)
      rw [if_pos h, if_pos h'', Category.assoc, op_comp, Functor.map_comp_apply]
    rw [if_neg h, map_constSimplex]
    by_cases h' : ∀ x, (g ≫ stdSimplex.objEquiv θ) x ≠ Fin.last (n + 1)
    swap
    · rw [if_neg h']
    rw [if_pos h']
    obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range θ).1 hθ
    have hjl : j ≠ Fin.last (n + 1) := by
      rintro rfl
      exact h fun x hx => hj ⟨x, hx⟩
    refine hs _ fun hsurj => ?_
    obtain ⟨x, hx⟩ := hsurj (j.castPred hjl)
    refine hj ⟨g x, ?_⟩
    have hx' : (Fin.last n).predAbove ((g ≫ stdSimplex.objEquiv θ) x) = j.castPred hjl := hx
    rw [Fin.predAbove_last_apply, dif_neg (h' x)] at hx'
    exact Fin.castPred_inj.1 hx'

/-- A map of a simplex that is a given sphere on the last face and the vertex on the other faces is
homotopic relative to the boundary to a simplex with these faces. -/
theorem exists_sphere_homotopicRel [KanComplex X] {n : ℕ} {s : X _⦋n⦌}
    (hs : ∀ {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌), ¬ Function.Surjective f → X.map f.op s = constSimplex v m)
    (f : C(_root_.stdSimplex ℝ (Fin (n + 2)), SSet.toTop.obj X))
    (hlast : ∀ t, f (_root_.stdSimplex.map (Fin.last (n + 1)).succAbove t) = simplexMap s t)
    (hrest : ∀ t i, i ≠ Fin.last (n + 1) → t i = 0 → f t = realizationPoint v) :
    ∃ z : X _⦋n + 1⦌, X.δ (Fin.last (n + 1)) z = s ∧
      (∀ i, i ≠ Fin.last (n + 1) → X.δ i z = constSimplex v n) ∧
      f.HomotopicRel (simplexMap z) {t | ∃ i, t i = 0} := by
  obtain ⟨z, hz, hzf⟩ := exists_simplex_homotopicRel (boundaryHom hs) f fun {m} θ t => by
    change f (_root_.stdSimplex.map (stdSimplex.objEquiv θ.1) t) =
      simplexMap (if _ then _ else _) t
    split_ifs with h
    · rw [simplexMap_map, ← hlast, _root_.stdSimplex.map_comp_apply]
      congr 2
      funext x
      exact (Fin.succ_last n ▸ Fin.succ_succAbove_predAbove (by simpa using h x)).symm
    · obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range θ.1).1 θ.2
      rw [simplexMap_constSimplex]
      refine hrest _ j (fun hl => h fun x hx => hj ⟨x, hx.trans hl.symm⟩) ?_
      rw [_root_.stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_eq_zero fun x hx => absurd ⟨x, (Finset.mem_filter.1 hx).2⟩ hj
  have hδ : ∀ i, X.δ i z =
      if ∀ x, Fin.succAbove i x ≠ Fin.last (n + 1) then
        X.map (SimplexCategory.δ i ≫ SimplexCategory.σ (Fin.last n)).op s
      else constSimplex v n := fun i => by
    conv_lhs => rw [← Equiv.apply_symm_apply yonedaEquiv z]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, hz]
    rfl
  refine ⟨z, ?_, fun i hi => ?_, hzf⟩
  · rw [hδ, if_pos fun x => Fin.succAbove_ne _ x,
      show SimplexCategory.δ (Fin.last (n + 1)) ≫ SimplexCategory.σ (Fin.last n) = 𝟙 _ from
        SimplexCategory.δ_comp_σ_succ' (Fin.succ_last n).symm]
    simp
  · rw [hδ, if_neg fun h' => ?_]
    obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hi.symm
    exact h' x hx

/-- A continuous function on a compact space that is constant on the fibres of a surjection onto a
Hausdorff space factors continuously. -/
theorem exists_factor {A B Y : Type*} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace B]
    [T2Space B] [TopologicalSpace Y] (q : C(A, B)) (hq : Function.Surjective q) (f : C(A, Y))
    (hf : ∀ a a', q a = q a' → f a = f a') : ∃ g : C(B, Y), ∀ a, g (q a) = f a := by
  have hquot : Topology.IsQuotientMap q :=
    IsClosedMap.isQuotientMap q.continuous.isClosedMap q.continuous hq
  exact ⟨hquot.lift f hf, fun a => DFunLike.congr_fun (hquot.lift_comp f hf) a⟩

/-- Every class is the class of a sphere. -/
theorem exists_sphereClass_eq [KanComplex X] {n : ℕ}
    (x : π_ (n + 1) (SSet.toTop.obj X) (realizationPoint v)) :
    ∃ s, sphereClass s = x := by
  induction x using Quotient.inductionOn with | h f => ?_
  obtain ⟨g, hg⟩ := exists_factor (cubeSimplex (n + 1)) (cubeSimplex_surjective _) f.1
    fun a a' h => (eq_or_mem_boundary_of_cubeSimplex_eq h).elim (congrArg _)
      fun h' => (GenLoop.boundary f a h'.1).trans (GenLoop.boundary f a' h'.2).symm
  have hzero : ∀ t : _root_.stdSimplex ℝ (Fin (n + 2)), ∀ i, t i = 0 →
      g t = realizationPoint v := by
    intro t i hi
    obtain ⟨c, rfl⟩ := cubeSimplex_surjective _ t
    exact (hg c).trans (GenLoop.boundary f c (mem_boundary_of_cubeSimplex_eq_zero hi))
  obtain ⟨z, h₁, h₂, ⟨H⟩⟩ := exists_sphere_homotopicRel (s := constSimplex v n)
    (fun h _ => map_constSimplex v h) g
    (fun t => (hzero _ _ (map_succAbove_self _ t)).trans (simplexMap_constSimplex v t).symm)
    fun t i _ hi => hzero t i hi
  have hσ : IsSphere v z := fun i => if h : i = Fin.last (n + 1) then h ▸ h₁ else h₂ i h
  refine ⟨⟨z, hσ⟩, (Quotient.sound ?_).symm⟩
  refine ⟨⟨⟨H.toContinuousMap.comp ((ContinuousMap.id I).prodMap (cubeSimplex (n + 1))),
    fun c => ?_, fun c => ?_⟩, fun τ c hc => ?_⟩⟩
  · exact (H.apply_zero _).trans (hg c)
  · exact H.apply_one _
  · exact (H.eq_fst τ (exists_cubeSimplex_eq_zero hc)).trans (hg c)

/-- A sphere with trivial class bounds. -/
theorem exists_of_sphereClass_eq_one [KanComplex X] {n : ℕ}
    {s : {s : X _⦋n + 1⦌ // IsSphere v s}} (h : sphereClass s = 1) :
    ∃ y : X _⦋n + 2⦌, X.δ (Fin.last (n + 2)) y = s.1 ∧
      ∀ i, i ≠ Fin.last (n + 2) → X.δ i y = constSimplex v (n + 1) := by
  obtain ⟨H⟩ : GenLoop.Homotopic (sphereLoop s.2) GenLoop.const :=
    Quotient.exact (h.trans HomotopyGroup.one_def)
  obtain ⟨K, hK⟩ := exists_factor ((ContinuousMap.id I).prodMap (cubeSimplex (n + 1)))
    (Function.surjective_id.prodMap (cubeSimplex_surjective _)) H.toContinuousMap
    fun ⟨τ, a⟩ ⟨τ', a'⟩ h => by
      obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 h
      rcases eq_or_mem_boundary_of_cubeSimplex_eq h' with rfl | ⟨ha, ha'⟩
      · rfl
      · exact ((H.eq_fst τ ha).trans (GenLoop.boundary _ a ha)).trans
          ((H.eq_fst τ ha').trans (GenLoop.boundary _ a' ha')).symm
  have hK₀ : ∀ t, K (0, t) = simplexMap s.1 t := fun t => by
    obtain ⟨c, rfl⟩ := cubeSimplex_surjective _ t
    exact (hK (0, c)).trans (H.apply_zero c)
  have hK₁ : ∀ t, K (1, t) = realizationPoint v := fun t => by
    obtain ⟨c, rfl⟩ := cubeSimplex_surjective _ t
    exact (hK (1, c)).trans (H.apply_one c)
  have hzero : ∀ τ t i, t i = 0 → K (τ, t) = realizationPoint v := fun τ t i hi => by
    obtain ⟨c, rfl⟩ := cubeSimplex_surjective _ t
    have hc := mem_boundary_of_cubeSimplex_eq_zero hi
    exact (hK (τ, c)).trans ((H.eq_fst τ hc).trans (GenLoop.boundary _ c hc))
  obtain ⟨f, hf⟩ := exists_factor coneLast coneLast_surjective K fun ⟨τ, t⟩ ⟨τ', t'⟩ h => by
    obtain rfl : τ = τ' := Subtype.ext (by
      simpa using DFunLike.congr_fun h (Fin.last (n + 2)))
    by_cases hτ : τ = 1
    · rw [hτ, hK₁, hK₁]
    · rw [show t = t' from _root_.stdSimplex.ext (funext fun j =>
        mul_left_cancel₀ (sub_ne_zero.2 fun h' => hτ (Subtype.ext h'.symm))
          (by simpa using DFunLike.congr_fun h j.castSucc))]
  obtain ⟨y, h₁, h₂, -⟩ := exists_sphere_homotopicRel (fun g hg => s.2.map_eq g hg) f
    (fun t => by
      rw [show _root_.stdSimplex.map (Fin.last (n + 2)).succAbove t = coneLast (0, t) from
        _root_.stdSimplex.ext (funext fun i => Fin.lastCases
          (by rw [map_succAbove_self, coneLast_last]; rfl)
          (fun j => by
            rw [← Fin.succAbove_last_apply, map_succAbove_succAbove, Fin.succAbove_last_apply,
              coneLast_castSucc]
            simp) i), hf, hK₀])
    fun t i hi ht => by
      obtain ⟨⟨τ, x⟩, rfl⟩ := coneLast_surjective t
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      rw [coneLast_castSucc, mul_eq_zero, sub_eq_zero] at ht
      rw [hf]
      rcases ht with hτ | hx
      · rw [show τ = 1 from Subtype.ext hτ.symm]
        exact hK₁ x
      · exact hzero τ x j hx
  exact ⟨y, h₁, h₂⟩

/-- A family of spheres on all faces but one bounds, the last face being a sphere. -/
theorem exists_sphere_filler [KanComplex X] {n : ℕ} (i : Fin (n + 3))
    (f : Fin (n + 3) → {s : X _⦋n + 1⦌ // IsSphere v s}) :
    ∃ y : X _⦋n + 2⦌, (∀ j, j ≠ i → X.δ j y = (f j).1) ∧ IsSphere v (X.δ i y) := by
  obtain ⟨y, hy⟩ := exists_filler i (fun j => (f j).1)
    fun j k _ _ _ => ((f j).2 _).trans ((f k).2 _).symm
  refine ⟨y, hy, fun l => ?_⟩
  rcases lt_or_ge l.castSucc i with hl | hl
  · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hl)
    have hle : l ≤ i' := Fin.le_iff_val_le_val.2 (by
      have := Fin.lt_def.1 hl
      simp at this
      omega)
    rw [← ConcreteCategory.comp_apply, SimplicialObject.δ_comp_δ _ hle, ConcreteCategory.comp_apply,
      hy _ hl.ne]
    exact (f _).2 i'
  · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2
      (ne_of_lt (lt_of_le_of_lt hl (Fin.castSucc_lt_last l)))
    have hle : i' ≤ l := Fin.castSucc_le_castSucc_iff.1 hl
    rw [← ConcreteCategory.comp_apply, ← SimplicialObject.δ_comp_δ _ hle,
      ConcreteCategory.comp_apply, hy _ (by
        intro h
        have := congrArg Fin.val h
        have := Fin.le_iff_val_le_val.1 hle
        simp at *
        omega)]
    exact (f _).2 i'

/-- One sphere in a dimension: the homotopy group is trivial. -/
theorem subsingleton_pi_of_forall_sphere [KanComplex X] {n : ℕ}
    (h : ∀ s : X _⦋n + 1⦌, IsSphere v s → s = constSimplex v (n + 1)) :
    Subsingleton (π_ (n + 1) (SSet.toTop.obj X) (realizationPoint v)) :=
  subsingleton_of_forall_eq 1 fun x => by
    obtain ⟨⟨s, hs⟩, rfl⟩ := exists_sphereClass_eq x
    obtain rfl := h s hs
    exact sphereClass_constSimplex n

/-- The homotopy group is any group onto which the spheres map multiplicatively on simplices of the
next dimension, with only bounding spheres in the kernel. -/
theorem nonempty_pi_mulEquiv [KanComplex X] {n : ℕ} {Γ : Type u'} [Group Γ]
    (φ : {s : X _⦋n + 1⦌ // IsSphere v s} → Γ) (hsurj : Function.Surjective φ)
    (hmul : ∀ y : X _⦋n + 2⦌,
      (∀ i : Fin (n + 3), (i : ℕ) < n → X.δ i y = constSimplex v (n + 1)) →
      ∀ a b c : {s : X _⦋n + 1⦌ // IsSphere v s}, X.δ (Fin.natAdd n 2 : Fin (n + 3)) y = a.1 →
        X.δ (Fin.natAdd n 0 : Fin (n + 3)) y = b.1 → X.δ (Fin.natAdd n 1 : Fin (n + 3)) y = c.1 →
          φ a * φ b = φ c)
    (hker : ∀ s, φ s = 1 → ∃ y : X _⦋n + 2⦌, X.δ (Fin.last (n + 2)) y = s.1 ∧
      ∀ i, i ≠ Fin.last (n + 2) → X.δ i y = constSimplex v (n + 1)) :
    Nonempty (π_ (n + 1) (SSet.toTop.obj X) (realizationPoint v) ≃* Γ) := by
  let e : {s : X _⦋n + 1⦌ // IsSphere v s} := ⟨_, isSphere_constSimplex v n⟩
  have hne : ∀ {i : Fin (n + 3)}, (i : ℕ) < n → ∀ k : Fin 3, i ≠ Fin.natAdd n k := by
    intro i hi k h
    rw [h, Fin.val_natAdd] at hi
    omega
  have rel : ∀ y : X _⦋n + 2⦌,
      (∀ i : Fin (n + 3), (i : ℕ) < n → X.δ i y = constSimplex v (n + 1)) →
      ∀ a b c : {s : X _⦋n + 1⦌ // IsSphere v s}, X.δ (Fin.natAdd n 2 : Fin (n + 3)) y = a.1 →
        X.δ (Fin.natAdd n 0 : Fin (n + 3)) y = b.1 → X.δ (Fin.natAdd n 1 : Fin (n + 3)) y = c.1 →
          φ a * φ b = φ c ∧ sphereClass b * sphereClass a = sphereClass c := by
    rintro y hy ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ rfl rfl rfl
    exact ⟨hmul y hy ⟨_, ha⟩ ⟨_, hb⟩ ⟨_, hc⟩ rfl rfl rfl,
      sphereClass_mul hy (Fin.forall_fin_succ.2 ⟨hb, Fin.forall_fin_succ.2
        ⟨hc, Fin.forall_fin_succ.2 ⟨ha, fun i => i.elim0⟩⟩⟩)⟩
  have hφe : φ e = 1 := mul_eq_left.1 (hmul (constSimplex v (n + 2))
    (fun i _ => δ_constSimplex v i) e e e (δ_constSimplex v _) (δ_constSimplex v _)
    (δ_constSimplex v _))
  have hone : ∀ s, φ s = 1 ↔ sphereClass s = 1 := by
    intro s
    constructor <;> intro hs
    · obtain ⟨y, h₁, h₂⟩ := hker s hs
      have := (rel y (fun i hi => h₂ i (hne hi 2)) s e e h₁ (h₂ _ (by simp [Fin.ext_iff]))
        (h₂ _ (by simp [Fin.ext_iff]))).2
      rwa [sphereClass_constSimplex, one_mul] at this
    · obtain ⟨y, h₁, h₂⟩ := exists_of_sphereClass_eq_one hs
      have := (rel y (fun i hi => h₂ i (hne hi 2)) s e e h₁ (h₂ _ (by simp [Fin.ext_iff]))
        (h₂ _ (by simp [Fin.ext_iff]))).1
      rwa [hφe, mul_one] at this
  have prod : ∀ a b, ∃ c, φ a * φ b = φ c ∧ sphereClass b * sphereClass a = sphereClass c := by
    intro a b
    obtain ⟨y, hy, hs⟩ := exists_sphere_filler (Fin.natAdd n 1)
      fun j => if j = Fin.natAdd n 2 then a else if j = Fin.natAdd n 0 then b else e
    refine ⟨⟨_, hs⟩, rel y (fun i hi => ?_) a b ⟨_, hs⟩ ?_ ?_ rfl⟩
    · rw [hy i (hne hi 1), if_neg (hne hi 2), if_neg (hne hi 0)]
    · rw [hy _ (by simp [Fin.ext_iff]), if_pos rfl]
    · rw [hy _ (by simp [Fin.ext_iff]), if_neg (by simp [Fin.ext_iff]), if_pos rfl]
  have inv : ∀ a, ∃ b, φ a * φ b = 1 ∧ sphereClass b * sphereClass a = 1 := by
    intro a
    obtain ⟨y, hy, hs⟩ := exists_sphere_filler (Fin.natAdd n 0)
      fun j => if j = Fin.natAdd n 2 then a else e
    refine ⟨⟨_, hs⟩, ?_⟩
    rw [← hφe, ← sphereClass_constSimplex (v := v) n]
    refine rel y (fun i hi => ?_) a ⟨_, hs⟩ e ?_ rfl ?_
    · rw [hy i (hne hi 0), if_neg (hne hi 2)]
    · rw [hy _ (by simp [Fin.ext_iff]), if_pos rfl]
    · rw [hy _ (by simp [Fin.ext_iff]), if_neg (by simp [Fin.ext_iff])]
  have hiff : ∀ a a', φ a = φ a' ↔ sphereClass a = sphereClass a' := by
    intro a a'
    obtain ⟨b, hb₁, hb₂⟩ := inv a
    obtain ⟨c, hc₁, hc₂⟩ := prod a' b
    have key : φ c = 1 ↔ sphereClass c = 1 := hone c
    rw [← hc₁, ← hc₂] at key
    constructor <;> intro h
    · have h1 := key.1 (by rw [← h, hb₁])
      rwa [← hb₂, mul_left_cancel_iff, eq_comm] at h1
    · have h1 := key.2 (by rw [← h, hb₂])
      rwa [← hb₁, mul_right_cancel_iff, eq_comm] at h1
  let θ : Γ → π_ (n + 1) (SSet.toTop.obj X) (realizationPoint v) :=
    fun g => (sphereClass (Function.surjInv hsurj g))⁻¹
  have hθ : ∀ a, θ (φ a) = (sphereClass a)⁻¹ := fun a =>
    inv_inj.2 ((hiff (Function.surjInv hsurj (φ a)) a).1 (Function.surjInv_eq hsurj (φ a)))
  refine ⟨(MulEquiv.ofBijective (MonoidHom.mk' θ fun g g' => ?_) ⟨fun g g' h => ?_,
    fun x => ?_⟩).symm⟩
  · obtain ⟨a, rfl⟩ := hsurj g
    obtain ⟨b, rfl⟩ := hsurj g'
    obtain ⟨c, h₁, h₂⟩ := prod a b
    rw [h₁, hθ, hθ, hθ, ← h₂, mul_inv_rev]
  · obtain ⟨a, rfl⟩ := hsurj g
    obtain ⟨b, rfl⟩ := hsurj g'
    replace h := (hθ a).symm.trans (h.trans (hθ b))
    rw [inv_inj] at h
    exact (hiff a b).2 h
  · obtain ⟨s, hs⟩ := exists_sphereClass_eq x⁻¹
    exact ⟨φ s, (hθ s).trans (by rw [hs, inv_inv])⟩

/-- The realisation is path connected when every vertex is joined to `v` by an edge. -/
theorem pathConnectedSpace_toTop
    (h : ∀ w : X _⦋0⦌, ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ X.δ 0 e = w) :
    PathConnectedSpace (SSet.toTop.obj X) := by
  have hv : ∀ (n : ℕ) (z : X _⦋n⦌) (t : _root_.stdSimplex ℝ (Fin (n + 1))),
      Joined (simplexMap z t) (realizationPoint v) := by
    intro n z t
    have : PathConnectedSpace (_root_.stdSimplex ℝ (Fin (n + 1))) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_stdSimplex _)
    let w := X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op z
    obtain ⟨e, he₁, he₀⟩ := h w
    have h₁ : Joined (simplexMap z t) (simplexMap w default) := by
      rw [simplexMap_map]
      exact (PathConnectedSpace.joined t _).map (simplexMap z).continuous
    have : PathConnectedSpace (_root_.stdSimplex ℝ (Fin 2)) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_stdSimplex _)
    refine h₁.trans ?_
    have h₂ : Joined (simplexMap (X.δ 0 e) default) (simplexMap (X.δ 1 e) default) := by
      rw [← simplexMap_succAbove, ← simplexMap_succAbove]
      exact (PathConnectedSpace.joined _ _).map (simplexMap e).continuous
    rw [he₀, he₁] at h₂
    exact h₂
  exact ⟨⟨realizationPoint v⟩, fun x y => by
    obtain ⟨n, z, t, rfl⟩ := exists_simplexMap_eq x
    obtain ⟨m, τ, t', rfl⟩ := exists_simplexMap_eq y
    exact (hv n z t).trans (hv m τ t').symm⟩

end SSet
