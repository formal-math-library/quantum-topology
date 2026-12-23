import Canon.AlgebraicTopology.Theta.Basic
import Canon.AlgebraicTopology.HomotopyLimit.Pullback
import Canon.Topology.Category.DeltaGenerated
import Mathlib.Tactic.FinCases

/-!
# Presheaves of sets on `Θ₁`

Material on the category `Θ₁` and on presheaves of discrete spaces on it that does not depend
on the notion of a Segal sheaf: weak homotopy equivalences between discrete spaces are the
bijections; morphisms of `Θ₁` are the monotone maps of vertices; the vertices of a Segal covering
square form a pushout of sets; the square `[1] ← [0] → [1]` with corner `[2]` is a Segal covering;
the diagram `[3] ⊃ {0 < 2}, {1 < 3} → [0]` is a univalence diagram.  The presheaves are the
nerve `Bℕ` of the monoid of natural numbers, the presheaf of colourings of the vertices (the
nerve of a category with exactly one morphism between any two objects) and the presheaf of
binary relations on the vertices.
-/

universe u v w

namespace Canon.Models.NatDeloopingTheta

open CategoryTheory Limits Opposite Simplicial unitInterval
open CategoryTheory.Theta

/-- Morphisms of `Θ_1` are determined by their map of `Δ`. -/
theorem theta_one_hom_ext {S T : Theta 1} (f g : S ⟶ T)
    (h : (Theta.toWreathHom f).base = (Theta.toWreathHom g).base) : f = g :=
  Quiver.Hom.unop_inj (show Theta.toWreathHom f = Theta.toWreathHom g from
    Wreath.Hom.ext' h fun _ _ _ _ =>
      Subsingleton.elim (α := (⟨PUnit.unit⟩ : Discrete PUnit) ⟶ ⟨PUnit.unit⟩) _ _)

/-- The objects of `Θ₀ᵒᵖ = ∗` are all equal. -/
theorem thetaOp_zero_obj_eq (a b : ↑(thetaOp 0)) : a = b := by
  rcases a with ⟨⟨⟩⟩; rcases b with ⟨⟨⟩⟩; rfl

/-- An isomorphism of Delta-generated spaces is a weak homotopy equivalence. -/
theorem weq_of_isIso {A B : DeltaGenerated.{u}} (f : A ⟶ B) [IsIso f] :
    DeltaGenerated.weakHomotopyEquivalences f := by
  set g := inv f
  have gf : ∀ a, g.hom.hom (f.hom.hom a) = a := fun a =>
    congrArg (fun k : A ⟶ A => k.hom.hom a) (IsIso.hom_inv_id f)
  have fg : ∀ b, f.hom.hom (g.hom.hom b) = b := fun b =>
    congrArg (fun k : B ⟶ B => k.hom.hom b) (IsIso.inv_hom_id f)
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun n x => ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · induction a with | mk a => induction b with | mk b =>
    obtain ⟨γ⟩ := (_root_.Quotient.exact h : Joined (f.hom.hom a) (f.hom.hom b)).map
      g.hom.hom.continuous
    rw [gf, gf] at γ
    exact ZerothHomotopy.sound γ
  · induction b with | mk b => exact ⟨ZerothHomotopy.mk (g.hom.hom b), by
      show ZerothHomotopy.mk (f.hom.hom (g.hom.hom b)) = _; rw [fg]⟩
  · induction a using _root_.Quotient.inductionOn with | h p =>
    induction b using _root_.Quotient.inductionOn with
    | h q =>
    obtain ⟨H⟩ := _root_.Quotient.exact h
    have H' := H.compContinuousMap g.hom.hom
    have ep : g.hom.hom.comp (f.hom.hom.comp p.1) = p.1 := ContinuousMap.ext fun _ => gf _
    have eq : g.hom.hom.comp (f.hom.hom.comp q.1) = q.1 := ContinuousMap.ext fun _ => gf _
    exact _root_.Quotient.sound ⟨ep ▸ eq ▸ H'⟩
  · induction b using _root_.Quotient.inductionOn with | h γ =>
    refine ⟨_root_.Quotient.mk _ ⟨g.hom.hom.comp γ.1, fun t ht => ?_⟩, ?_⟩
    · show g.hom.hom (γ.1 t) = x
      rw [γ.2 t ht, gf]
    · exact congrArg (_root_.Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun _ => fg _))

/-- A bijection of discrete spaces is a weak homotopy equivalence. -/
theorem weq_of_bijective {A B : TopCat.{u}} [DiscreteTopology A] [DiscreteTopology B]
    (f : A ⟶ B) (hf : Function.Bijective f) :
    DeltaGenerated.weakHomotopyEquivalences (TopCat.toDeltaGenerated.map f) := by
  let e : A ≃ₜ B := { Equiv.ofBijective f hf with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }
  have : IsIso f := (TopCat.isoOfHomeo e).isIso_hom
  exact weq_of_isIso _

/-- A path in a discrete space is constant. -/
theorem path_const {D : Type*} [TopologicalSpace D] [DiscreteTopology D] (γ : C(I, D)) (t : I) :
    γ t = γ 0 :=
  PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) γ.continuous

/-- The space of paths in a discrete space is discrete: a path is constant, and the paths with
a given value at `0` form an open set. -/
theorem discreteTopology_continuousMap {D : Type*} [TopologicalSpace D] [DiscreteTopology D] :
    DiscreteTopology C(I, D) :=
  discreteTopology_iff_isOpen_singleton.2 fun f => by
    have h : ({f} : Set C(I, D)) = (fun g : C(I, D) => g 0) ⁻¹' {f 0} := Set.ext fun g =>
      ⟨fun hg => congrArg (fun k : C(I, D) => k 0) hg, fun hg => ContinuousMap.ext fun t =>
        (path_const g t).trans (hg.trans (path_const f t).symm)⟩
    rw [h]
    exact (isOpen_discrete _).preimage (continuous_eval_const (F := C(I, D)) 0)

/-- The Delta-generated coreflection of a discrete space is discrete. -/
theorem discreteTopology_coreflection (B : TopCat.{u}) [DiscreteTopology B] :
    DiscreteTopology (TopCat.toDeltaGenerated.obj B) :=
  discreteTopology_iff_isOpen_singleton.2 fun x =>
    (isOpen_discrete ({x} : Set B)).preimage Topology.WithGeneratedByTopology.continuous_equiv

attribute [local instance] discreteTopology_continuousMap discreteTopology_coreflection

/-- The vertices `{0, …, m}` of `T = [m] ∈ Θ₁`. -/
abbrev vertices (T : Theta 1) : Type := Fin (T.toWreath.base.unop.len + 1)

/-- The map of vertices `[m] → [m']` underlying a morphism of `Θ₁`. -/
abbrev vertexMap {S T : Theta 1} (f : S ⟶ T) : vertices S → vertices T :=
  (Theta.toWreathHom f).base.unop.toOrderHom

/-- Morphisms of `Θ₁` with the same map of vertices are equal. -/
theorem hom_ext_of_vertexMap {S T : Theta 1} {f g : S ⟶ T}
    (h : ∀ x, vertexMap f x = vertexMap g x) : f = g :=
  theta_one_hom_ext f g
    (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))))

/-- The map `T → [1]` of `Θ₁` sending a vertex `x` to `1` iff `k ≤ x`. -/
def stepHom (T : Theta 1) (k : ℕ) : T ⟶ (Theta.horizontal 0).obj ⦋1⦌ :=
  Quiver.Hom.op ⟨(SimplexCategory.mkHom (n := T.toWreath.base.unop.len)
    ⟨fun x => if k ≤ x.val then 1 else 0, fun x y (hxy : x ≤ y) => by
      have : x.val ≤ y.val := hxy
      change (if k ≤ x.val then (1 : Fin 2) else 0) ≤ if k ≤ y.val then 1 else 0
      split_ifs <;> first | exact le_rfl | decide | (exfalso; omega)⟩).op,
    fun _ _ _ => eqToHom (thetaOp_zero_obj_eq _ _)⟩

/-- An inert morphism of `Θ₁` is injective on vertices. -/
theorem vertexMap_injective {S T : Theta 1} {f : S ⟶ T} (hf : Theta.inert 1 f) :
    Function.Injective (vertexMap f) := by
  obtain ⟨c, hc⟩ := hf.1
  intro x y hxy
  have h := congrArg Fin.val hxy
  rw [hc, hc] at h
  exact Fin.ext (by omega)

/-- The vertices of the corner of a Segal covering square of `Θ₁` come from the two sides. -/
theorem vertex_cover {sq : Square (Theta 1)} (hsq : Theta.IsSegalCovering sq)
    (v : vertices sq.X₄) : (∃ a, vertexMap sq.f₂₄ a = v) ∨ ∃ b, vertexMap sq.f₃₄ b = v := by
  by_contra hv
  have key : ∀ x : vertices sq.X₄, x ≠ v →
      vertexMap (stepHom _ v.val) x = vertexMap (stepHom _ (v.val + 1)) x := fun x hx => by
    change (if v.val ≤ x.val then (1 : Fin 2) else 0) = if v.val + 1 ≤ x.val then 1 else 0
    have : x.val ≠ v.val := fun h => hx (Fin.ext h)
    split_ifs <;> first | rfl | (exfalso; omega)
  have e := hsq.1.hom_ext (k := stepHom _ v.val) (l := stepHom _ (v.val + 1))
    (hom_ext_of_vertexMap fun a => key _ fun h => hv (Or.inl ⟨a, h⟩))
    (hom_ext_of_vertexMap fun b => key _ fun h => hv (Or.inr ⟨b, h⟩))
  have h := congrArg (fun φ => vertexMap φ v) e
  change (if v.val ≤ v.val then (1 : Fin 2) else 0) = if v.val + 1 ≤ v.val then 1 else 0 at h
  rw [if_pos le_rfl, if_neg (by omega)] at h
  exact absurd h (by decide)

/-- Two shifts `t ↦ c₂ + t`, `t ↦ c₃ + t` on `{0, …, l}` and a pair `(a, b)` not of the form
`(c₂ + t, c₃ + t)` are separated by a pair of step functions agreeing along the shifts. -/
theorem exists_step_separating (a b c₂ c₃ l : ℕ) (h : ¬ ∃ t ≤ l, a = c₂ + t ∧ b = c₃ + t) :
    ∃ k₂ k₃ : ℕ, (∀ t ≤ l, (k₂ ≤ c₂ + t ↔ k₃ ≤ c₃ + t)) ∧ ¬ (k₂ ≤ a ↔ k₃ ≤ b) := by
  rcases lt_trichotomy (a + c₃) (b + c₂) with hlt | heq | hgt
  · exact ⟨c₂ + b - c₃, b, fun t _ => by omega, by omega⟩
  · by_cases ha : a < c₂
    · exact ⟨a + 1, 0, fun t _ => by omega, by omega⟩
    · by_cases ha' : a ≤ c₂ + l
      · exact absurd ⟨a - c₂, by omega, by omega, by omega⟩ h
      · exact ⟨a, b + 1, fun t _ => by omega, by omega⟩
  · exact ⟨a, c₃ + a - c₂, fun t _ => by omega, by omega⟩

/-- Two vertices of the sides of a Segal covering square of `Θ₁` with the same image in the
corner come from one vertex of the base. -/
theorem vertex_glue {sq : Square (Theta 1)} (hsq : Theta.IsSegalCovering sq)
    (a : vertices sq.X₂) (b : vertices sq.X₃) (hab : vertexMap sq.f₂₄ a = vertexMap sq.f₃₄ b) :
    ∃ c, vertexMap sq.f₁₂ c = a ∧ vertexMap sq.f₁₃ c = b := by
  by_contra hc
  obtain ⟨c₂, hc₂⟩ := hsq.2.1.1
  obtain ⟨c₃, hc₃⟩ := hsq.2.2.1.1
  obtain ⟨k₂, k₃, hk, hsep⟩ := exists_step_separating a.val b.val c₂ c₃
    sq.X₁.toWreath.base.unop.len (by
      rintro ⟨t, ht, ha, hb⟩
      exact hc ⟨⟨t, by omega⟩, Fin.ext ((hc₂ _).trans ha.symm), Fin.ext ((hc₃ _).trans hb.symm)⟩)
  have w : sq.f₁₂ ≫ stepHom _ k₂ = sq.f₁₃ ≫ stepHom _ k₃ := hom_ext_of_vertexMap fun t => by
    change (if k₂ ≤ (vertexMap sq.f₁₂ t).val then (1 : Fin 2) else 0) =
      if k₃ ≤ (vertexMap sq.f₁₃ t).val then 1 else 0
    rw [hc₂, hc₃]
    have := hk t.val (Nat.le_of_lt_succ t.isLt)
    split_ifs <;> first | rfl | (exfalso; tauto)
  have e₂ := congrArg (fun φ => vertexMap φ a) (hsq.1.inl_desc _ _ w)
  have e₃ := congrArg (fun φ => vertexMap φ b) (hsq.1.inr_desc _ _ w)
  change vertexMap (hsq.1.desc _ _ w) (vertexMap sq.f₂₄ a) =
    (if k₂ ≤ a.val then (1 : Fin 2) else 0) at e₂
  change vertexMap (hsq.1.desc _ _ w) (vertexMap sq.f₃₄ b) =
    (if k₃ ≤ b.val then (1 : Fin 2) else 0) at e₃
  rw [hab] at e₂
  have := e₂.symm.trans e₃
  split_ifs at this <;> first | tauto | exact absurd (congrArg Fin.val this) (by simp)

/-- The `m`-simplices of `Bℕ` on a vertex set `V`: edge lengths `d i j ∈ ℤ`, additive along
`i, j, k` and non-negative for `i ≤ j`. -/
def NatSimplex (V : Type) [Preorder V] : Type :=
  {d : V → V → ℤ // (∀ i j k, d i j + d j k = d i k) ∧ ∀ i j, i ≤ j → 0 ≤ d i j}

/-- The degenerate simplex: all edges of length `0`. -/
def NatSimplex.zero (V : Type) [Preorder V] : NatSimplex V :=
  ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ _ => le_rfl⟩

/-- Restriction of a simplex along a monotone map of vertices. -/
def NatSimplex.restrict {V W : Type} [Preorder V] [Preorder W] (g : W → V) (hg : Monotone g)
    (x : NatSimplex V) : NatSimplex W :=
  ⟨fun i j => x.1 (g i) (g j), fun _ _ _ => x.2.1 _ _ _, fun _ _ h => x.2.2 _ _ (hg h)⟩

/-- Two simplices with the same edge lengths are equal. -/
theorem NatSimplex.ext' {V : Type} [Preorder V] {x y : NatSimplex V}
    (h : ∀ i j, x.1 i j = y.1 i j) : x = y :=
  Subtype.ext (funext fun i => funext fun j => h i j)

/-- The edge from a vertex to itself has length `0`. -/
theorem NatSimplex.self {V : Type} [Preorder V] (x : NatSimplex V) (i : V) : x.1 i i = 0 := by
  have := x.2.1 i i i
  omega

/-- On a one-vertex set there is only the degenerate simplex. -/
theorem NatSimplex.subsingleton {V : Type} [Preorder V] [Subsingleton V] :
    Subsingleton (NatSimplex V) :=
  ⟨fun x y => NatSimplex.ext' fun i j => by
    obtain rfl := Subsingleton.elim i j
    rw [x.self, y.self]⟩

/-- The discrete nerve `Bℕ` of the monoid `(ℕ, +)`, a presheaf of discrete spaces on `Θ₁`:
`[m] ↦ ℕ^m`, as edge lengths on the vertices `{0, …, m}`. -/
def natNerve : (Theta 1)ᵒᵖ ⥤ TopCat.{0} where
  obj T := TopCat.discrete.obj (NatSimplex (vertices T.unop))
  map f := TopCat.discrete.map (TypeCat.ofHom (NatSimplex.restrict (vertexMap f.unop)
    (Theta.toWreathHom f.unop).base.unop.toOrderHom.monotone))

/-- The edge lengths of a simplex of `Bℕ`. -/
abbrev edge {T : (Theta 1)ᵒᵖ} (x : natNerve.obj T) : vertices T.unop → vertices T.unop → ℤ :=
  (show NatSimplex (vertices T.unop) from x).1

/-- Edge lengths add along three vertices. -/
theorem edge_add {T : (Theta 1)ᵒᵖ} (x : natNerve.obj T) (i j k : vertices T.unop) :
    edge x i j + edge x j k = edge x i k :=
  (show NatSimplex (vertices T.unop) from x).2.1 i j k

/-- An edge from a vertex to a later one has non-negative length. -/
theorem edge_nonneg {T : (Theta 1)ᵒᵖ} (x : natNerve.obj T) {i j : vertices T.unop}
    (h : i ≤ j) : 0 ≤ edge x i j :=
  (show NatSimplex (vertices T.unop) from x).2.2 i j h

/-- Two simplices of `Bℕ` with the same edge lengths are equal. -/
theorem natNerve_ext {T : (Theta 1)ᵒᵖ} {x y : natNerve.obj T}
    (h : ∀ i j, edge x i j = edge y i j) : x = y :=
  NatSimplex.ext' h

/-- An inert map of `Θ₁` reflects the order of vertices. -/
theorem le_of_vertexMap_le {S T : Theta 1} {g : S ⟶ T} (hg : Theta.inert 1 g)
    {i j : vertices S} (h : vertexMap g i ≤ vertexMap g j) : i ≤ j := by
  obtain ⟨c, hc⟩ := hg.1
  have hc' : ∀ j, (vertexMap g j).val = c + j.val := hc
  have h' : (vertexMap g i).val ≤ (vertexMap g j).val := h
  rw [hc', hc'] at h'
  exact Fin.mk_le_mk.mpr (by omega)

/-- A vertex outside the (interval) image of an inert map, below a vertex of the image, lies
below the whole image. -/
theorem lt_of_not_mem_of_le {S T : Theta 1} {g : S ⟶ T} (hg : Theta.inert 1 g)
    {u : vertices T} (hu : ¬ ∃ t, vertexMap g t = u) {t : vertices S} (ht : u ≤ vertexMap g t)
    (s : vertices S) : u < vertexMap g s := by
  obtain ⟨c, hc⟩ := hg.1
  have hc' : ∀ j, (vertexMap g j).val = c + j.val := hc
  have ht' : u.val ≤ (vertexMap g t).val := ht
  rw [hc'] at ht'
  suffices h : u.val < (vertexMap g s).val from h
  rw [hc']
  by_contra hs
  exact hu ⟨⟨u.val - c, by have := t.isLt; omega⟩, Fin.ext (by rw [hc']; simp only; omega)⟩

/-- A vertex outside the (interval) image of an inert map, above a vertex of the image, lies
above the whole image. -/
theorem lt_of_not_mem_of_ge {S T : Theta 1} {g : S ⟶ T} (hg : Theta.inert 1 g)
    {v : vertices T} (hv : ¬ ∃ t, vertexMap g t = v) {t : vertices S} (ht : vertexMap g t ≤ v)
    (s : vertices S) : vertexMap g s < v := by
  obtain ⟨c, hc⟩ := hg.1
  have hc' : ∀ j, (vertexMap g j).val = c + j.val := hc
  have ht' : (vertexMap g t).val ≤ v.val := ht
  rw [hc'] at ht'
  suffices h : (vertexMap g s).val < v.val from h
  rw [hc']
  by_contra hs
  exact hv ⟨⟨v.val - c, by have := s.isLt; omega⟩, Fin.ext (by rw [hc']; simp only; omega)⟩

/-- An object of `Θ₁` isomorphic to one with a single vertex has a single vertex. -/
theorem subsingleton_vertices_of_iso {S T : Theta 1} (φ : S ≅ T) [Subsingleton (vertices T)] :
    Subsingleton (vertices S) :=
  ⟨fun x y => by
    have h : ∀ z, vertexMap φ.inv (vertexMap φ.hom z) = z := fun z => by
      change vertexMap (φ.hom ≫ φ.inv) z = z
      rw [φ.hom_inv_id]
      rfl
    rw [← h x, ← h y, Subsingleton.elim (vertexMap φ.hom x) (vertexMap φ.hom y)]⟩

/-- `Bℕ` has a single object (the degenerate `0`-simplex). -/
theorem objects_subsingleton : Subsingleton (natNerve.obj (op (cell 1 0 (Nat.zero_le 1)))) :=
  NatSimplex.subsingleton (V := Fin 1)

/-- The base point of `Bℕ`, its unique object. -/
def natBase : natNerve.obj (op (cell 1 0 (Nat.zero_le 1))) := NatSimplex.zero _

/-- The `1`-simplex of `Bℕ` of length `m`: the edge `i → j` has length `m (j - i)`. -/
def natEdge (m : ℕ) : NatSimplex (Fin 2) :=
  ⟨fun i j => (m : ℤ) * ((j.val : ℤ) - i.val), fun _ _ _ => by ring,
    fun i j (h : i.val ≤ j.val) => mul_nonneg (by positivity) (by omega)⟩

/-- A `1`-simplex of `Bℕ` is determined by the length of its edge `0 → 1`. -/
theorem NatSimplex.fin_two (d : NatSimplex (Fin 2)) (i j : Fin 2) :
    d.1 0 1 * ((j.val : ℤ) - i.val) = d.1 i j := by
  have h10 := d.2.1 1 0 1
  have s0 := d.self 0
  have s1 := d.self 1
  fin_cases i <;> fin_cases j <;> simp <;> omega

/-- Composition in `Bℕ` is addition: the long edge `0 → 2` of a `2`-simplex has the sum of the
lengths of the edges `0 → 1` and `1 → 2`. -/
theorem NatSimplex.compose (d : NatSimplex (Fin 3)) : d.1 0 2 = d.1 0 1 + d.1 1 2 :=
  (d.2.1 0 1 2).symm

/-- Every pair of lengths `m, m'` is the pair of short edges of a `2`-simplex of `Bℕ`. -/
def NatSimplex.ofPair (m m' : ℕ) : NatSimplex (Fin 3) :=
  ⟨fun i j => (if 1 ≤ j.val then (m : ℤ) else 0) + (if 2 ≤ j.val then (m' : ℤ) else 0) -
      ((if 1 ≤ i.val then (m : ℤ) else 0) + (if 2 ≤ i.val then (m' : ℤ) else 0)),
    fun _ _ _ => by ring, fun i j (h : i.val ≤ j.val) => by dsimp only; split_ifs <;> omega⟩

/-- The short edges of `NatSimplex.ofPair m m'` have lengths `m` and `m'`. -/
theorem NatSimplex.ofPair_edges (m m' : ℕ) :
    (NatSimplex.ofPair m m').1 0 1 = m ∧ (NatSimplex.ofPair m m').1 1 2 = m' := by
  simp [NatSimplex.ofPair]

/-! ### Weak homotopy equivalences between discrete spaces -/

/-- A weak homotopy equivalence between discrete spaces is a bijection. -/
theorem bijective_of_weq {A B : TopCat.{u}} [DiscreteTopology A] [DiscreteTopology B]
    (f : A ⟶ B)
    (hf : DeltaGenerated.weakHomotopyEquivalences (TopCat.toDeltaGenerated.map f)) :
    Function.Bijective f := by
  let eA : TopCat.toDeltaGenerated.obj A ≃ A :=
    Topology.WithGeneratedByTopology.equiv (X := fun n : ℕ ↦ Fin n → ℝ) (Y := A)
  let eB : TopCat.toDeltaGenerated.obj B ≃ B :=
    Topology.WithGeneratedByTopology.equiv (X := fun n : ℕ ↦ Fin n → ℝ) (Y := B)
  refine ⟨fun a a' h => ?_, fun b => ?_⟩
  · obtain ⟨γ⟩ := (_root_.Quotient.exact (hf.1.1 (a₁ := ZerothHomotopy.mk (eA.symm a))
      (a₂ := ZerothHomotopy.mk (eA.symm a'))
      (congrArg (fun y => ZerothHomotopy.mk (eB.symm y)) h)) : Joined _ _)
    have e := path_const γ.toContinuousMap 1
    exact congrArg eA ((γ.source'.symm.trans e.symm).trans γ.target')
  · obtain ⟨c, hc⟩ := hf.1.2 (ZerothHomotopy.mk (eB.symm b))
    induction c using ZerothHomotopy.rec with
    | mk x =>
      obtain ⟨γ⟩ := (_root_.Quotient.exact hc : Joined _ _)
      have e := path_const γ.toContinuousMap 1
      exact ⟨eA x, congrArg eB ((γ.source'.symm.trans e.symm).trans γ.target')⟩

/-- For a discrete base the homotopy pullback is the pullback: a map into the homotopy pullback
`Y ×ʰ_X Z` is bijective if and only if every pair `(y, z)` with the same image in `X` is the pair
of components of exactly one point of the source. -/
theorem bijective_toHomotopyPullback_iff {X : Type u} {Y : Type v} {Z : Type w} {W : Type*}
    [TopologicalSpace X] [DiscreteTopology X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : C(Y, X)) (q : C(Z, X)) (c : W → ContinuousMap.HomotopyPullback p q) :
    Function.Bijective c ↔
      ∀ y z, p y = q z → ∃! x, (c x).1.2.1 = y ∧ (c x).1.2.2 = z := by
  have key : ∀ a b : ContinuousMap.HomotopyPullback p q,
      a.1.2.1 = b.1.2.1 → a.1.2.2 = b.1.2.2 → a = b := fun a b h₁ h₂ =>
    Subtype.ext (Prod.ext (ContinuousMap.ext fun t => by
      rw [path_const a.1.1 t, path_const b.1.1 t, a.2.1, b.2.1, h₁]) (Prod.ext h₁ h₂))
  have compat : ∀ a : ContinuousMap.HomotopyPullback p q, p a.1.2.1 = q a.1.2.2 := fun a =>
    a.2.1.symm.trans ((path_const a.1.1 1).symm.trans a.2.2)
  constructor
  · intro hc y z hyz
    obtain ⟨x, hx⟩ := hc.2 ⟨(ContinuousMap.const I (p y), y, z), rfl, hyz⟩
    exact ⟨x, ⟨congrArg (fun a => a.1.2.1) hx, congrArg (fun a => a.1.2.2) hx⟩,
      fun x' hx' => hc.1 (key _ _ (hx'.1.trans (congrArg (fun a => a.1.2.1) hx).symm)
        (hx'.2.trans (congrArg (fun a => a.1.2.2) hx).symm))⟩
  · intro h
    refine ⟨fun x x' hxx' => ?_, fun a => ?_⟩
    · obtain ⟨x₀, -, hu⟩ := h _ _ (compat (c x))
      exact (hu x ⟨rfl, rfl⟩).trans (hu x' ⟨congrArg (fun a => a.1.2.1) hxx'.symm,
        congrArg (fun a => a.1.2.2) hxx'.symm⟩).symm
    · obtain ⟨x, ⟨h₁, h₂⟩, -⟩ := h _ _ (compat a)
      exact ⟨x, key _ _ h₁ h₂⟩

/-! ### Morphisms of `Θ₁` from monotone maps of vertices -/

/-- The morphism of `Θ₁` with a given monotone map of vertices. -/
def homOfMonotone {S T : Theta 1} (g : vertices S → vertices T) (hg : Monotone g) : S ⟶ T :=
  Quiver.Hom.op ⟨(SimplexCategory.mkHom (n := S.toWreath.base.unop.len)
    (m := T.toWreath.base.unop.len) ⟨g, hg⟩).op, fun _ _ _ => eqToHom (thetaOp_zero_obj_eq _ _)⟩

/-- The map of vertices of the morphism built from a monotone map is that map. -/
theorem vertexMap_homOfMonotone {S T : Theta 1} (g : vertices S → vertices T) (hg : Monotone g) :
    vertexMap (homOfMonotone g hg) = g :=
  rfl

/-- The map of vertices of a morphism of `Θ₁` is monotone. -/
theorem vertexMap_monotone {S T : Theta 1} (f : S ⟶ T) : Monotone (vertexMap f) :=
  (Theta.toWreathHom f).base.unop.toOrderHom.monotone

/-- The object `[m]` of `Θ₁`, with vertices `0, …, m`. -/
abbrev simplex (m : ℕ) : Theta 1 := (Theta.horizontal 0).obj ⦋m⦌

/-- A morphism of `Θ₁` whose map of vertices is a shift `j ↦ c + j` is inert. -/
theorem inert_of_shift {S T : Theta 1} (f : S ⟶ T) (c : ℕ)
    (h : ∀ j, (vertexMap f j).val = c + j.val) : Theta.inert 1 f :=
  ⟨⟨c, h⟩, fun _ _ _ => trivial⟩

/-! ### The spine of `[2]` -/

/-- The vertex `k` of `[m]`, as a morphism `[0] → [m]` of `Θ₁`. -/
def vertexHom (m : ℕ) (k : Fin (m + 1)) : simplex 0 ⟶ simplex m :=
  homOfMonotone (S := simplex 0) (T := simplex m) (fun _ => k) fun _ _ _ => le_rfl

/-- The edge `{0 < 1}` of `[2]`, as a morphism `[1] → [2]` of `Θ₁`. -/
def firstEdge : simplex 1 ⟶ simplex 2 :=
  homOfMonotone (S := simplex 1) (T := simplex 2) (Fin.castSucc : Fin 2 → Fin 3)
    Fin.strictMono_castSucc.monotone

/-- The edge `{1 < 2}` of `[2]`, as a morphism `[1] → [2]` of `Θ₁`. -/
def lastEdge : simplex 1 ⟶ simplex 2 :=
  homOfMonotone (S := simplex 1) (T := simplex 2) (Fin.succ : Fin 2 → Fin 3)
    Fin.strictMono_succ.monotone

/-- The square of `Θ₁` that covers `[2]` by its edges `{0 < 1}` and `{1 < 2}`, which meet in the
vertex `1`: the target of the first edge and the source of the last. -/
def spineSquare : Square (Theta 1) where
  X₁ := simplex 0
  X₂ := simplex 1
  X₃ := simplex 1
  X₄ := simplex 2
  f₁₂ := vertexHom 1 1
  f₁₃ := vertexHom 1 0
  f₂₄ := firstEdge
  f₃₄ := lastEdge
  fac := hom_ext_of_vertexMap fun _ => rfl

/-- The vertices of a cocone under the spine of `[2]`: those of the first edge, then the last
vertex of the last edge. -/
def spineGlue (s : PushoutCocone spineSquare.f₁₂ spineSquare.f₁₃) : Fin 3 → vertices s.pt :=
  ![vertexMap s.inl (0 : Fin 2), vertexMap s.inl (1 : Fin 2), vertexMap s.inr (1 : Fin 2)]

/-- The vertices of a cocone under the spine of `[2]` are in monotone order: the first edge ends
where the last edge starts. -/
theorem spineGlue_monotone (s : PushoutCocone spineSquare.f₁₂ spineSquare.f₁₃) :
    Monotone (spineGlue s) := by
  have h : vertexMap s.inl (1 : Fin 2) = vertexMap s.inr (0 : Fin 2) :=
    congrArg (fun φ => vertexMap φ (0 : Fin 1)) s.condition
  refine Fin.monotone_iff_le_succ.2 fun i => ?_
  fin_cases i
  · exact vertexMap_monotone s.inl (show (0 : Fin 2) ≤ 1 by decide)
  · exact h.le.trans (vertexMap_monotone s.inr (show (0 : Fin 2) ≤ 1 by decide))

/-- The square covering `[2]` by its two short edges is a Segal covering. -/
theorem isSegalCovering_spineSquare : Theta.IsSegalCovering spineSquare := by
  refine ⟨⟨⟨spineSquare.fac⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => homOfMonotone (S := simplex 2) (spineGlue s) (spineGlue_monotone s))
    (fun s => hom_ext_of_vertexMap fun x => ?_) (fun s => hom_ext_of_vertexMap fun x => ?_)
    (fun s m h₁ h₂ => hom_ext_of_vertexMap fun x => ?_)⟩⟩,
    inert_of_shift _ 1 fun j => ?_, inert_of_shift _ 0 fun j => ?_, inert_of_shift _ 0 fun j => ?_,
    inert_of_shift _ 1 fun j => ?_, inert_of_shift _ 1 fun j => ?_⟩
  · change spineGlue s ((x : Fin 2).castSucc) = vertexMap s.inl x
    fin_cases x <;> rfl
  · change spineGlue s ((x : Fin 2).succ) = vertexMap s.inr x
    have h : vertexMap s.inl (1 : Fin 2) = vertexMap s.inr (0 : Fin 2) :=
      congrArg (fun φ => vertexMap φ (0 : Fin 1)) s.condition
    fin_cases x
    · exact h
    · rfl
  · have e₁ : ∀ i : Fin 2, vertexMap m (i.castSucc : Fin 3) = vertexMap s.inl i := fun i =>
      congrArg (fun φ => vertexMap φ i) h₁
    have e₂ : ∀ i : Fin 2, vertexMap m (i.succ : Fin 3) = vertexMap s.inr i := fun i =>
      congrArg (fun φ => vertexMap φ i) h₂
    change vertexMap m (x : Fin 3) = spineGlue s x
    fin_cases x
    · exact e₁ 0
    · exact e₁ 1
    · exact e₂ 1
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · change ((j : Fin 2).castSucc : Fin 3).val = 0 + j.val
    simp
  · change ((j : Fin 2).succ : Fin 3).val = 1 + j.val
    simp [add_comm]
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl

/-! ### Trivial coverings -/

/-- The square of identities of an object of `Θ₁`. -/
def idSquare (T : Theta 1) : Square (Theta 1) where
  X₁ := T
  X₂ := T
  X₃ := T
  X₄ := T
  f₁₂ := 𝟙 T
  f₁₃ := 𝟙 T
  f₂₄ := 𝟙 T
  f₃₄ := 𝟙 T
  fac := rfl

/-- The square of identities of an object of `Θ₁` is a Segal covering. -/
theorem isSegalCovering_idSquare (T : Theta 1) : Theta.IsSegalCovering (idSquare T) :=
  have h : Theta.inert 1 (𝟙 T) := inert_of_shift _ 0 fun _ => (Nat.zero_add _).symm
  ⟨IsPushout.id_vert (𝟙 T), h, h, h, h, (Category.id_comp (𝟙 T)).symm ▸ h⟩

/-! ### Gluing functions on the vertices of a Segal covering -/

/-- The vertices of a Segal covering square of `Θ₁` form a pushout of sets: two functions on the
vertices of the two sides that agree on the vertices of the base are the restrictions of exactly
one function on the vertices of the corner. -/
theorem existsUnique_comp_vertexMap {sq : Square (Theta 1)} (hsq : Theta.IsSegalCovering sq)
    {B : Type*} (a : vertices sq.X₂ → B) (b : vertices sq.X₃ → B)
    (w : a ∘ vertexMap sq.f₁₂ = b ∘ vertexMap sq.f₁₃) :
    ∃! x : vertices sq.X₄ → B, x ∘ vertexMap sq.f₂₄ = a ∧ x ∘ vertexMap sq.f₃₄ = b := by
  classical
  let x : vertices sq.X₄ → B := fun v =>
    if h : ∃ i, vertexMap sq.f₂₄ i = v then a h.choose
    else if h' : ∃ j, vertexMap sq.f₃₄ j = v then b h'.choose else a (vertexMap sq.f₁₂ 0)
  have h₂ : ∀ i, x (vertexMap sq.f₂₄ i) = a i := fun i => by
    change (if h : _ then _ else _) = _
    rw [dif_pos ⟨i, rfl⟩]
    exact congrArg a (vertexMap_injective hsq.2.2.2.1
      (⟨i, rfl⟩ : ∃ i', vertexMap sq.f₂₄ i' = vertexMap sq.f₂₄ i).choose_spec)
  have h₃ : ∀ j, x (vertexMap sq.f₃₄ j) = b j := fun j => by
    change (if h : _ then _ else _) = _
    by_cases h : ∃ i, vertexMap sq.f₂₄ i = vertexMap sq.f₃₄ j
    · rw [dif_pos h]
      obtain ⟨c, hc₁, hc₂⟩ := vertex_glue hsq _ _ h.choose_spec
      rw [← hc₁, ← hc₂]
      exact congrFun w c
    · rw [dif_neg h, dif_pos ⟨j, rfl⟩]
      exact congrArg b (vertexMap_injective hsq.2.2.2.2.1
        (⟨j, rfl⟩ : ∃ j', vertexMap sq.f₃₄ j' = vertexMap sq.f₃₄ j).choose_spec)
  refine ⟨x, ⟨funext h₂, funext h₃⟩, fun y hy => funext fun v => ?_⟩
  rcases vertex_cover hsq v with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact (congrFun hy.1 i).trans (h₂ i).symm
  · exact (congrFun hy.2 j).trans (h₃ j).symm

/-! ### Colourings of the vertices -/

/-- The presheaf of `B`-colourings of the vertices, a presheaf of discrete spaces on `Θ₁`: the
nerve of the category with set of objects `B` and exactly one morphism between any two
objects. -/
abbrev colourNerve (B : Type) : (Theta 1)ᵒᵖ ⥤ TopCat.{0} where
  obj T := TopCat.discrete.obj (vertices T.unop → B)
  map f := TopCat.discrete.map (TypeCat.ofHom fun x => x ∘ vertexMap f.unop)

/-- Colourings of the two sides of a Segal covering square that agree on the base are the
restrictions of exactly one colouring of the corner. -/
theorem colourNerve_existsUnique (B : Type) {sq : Square (Theta 1)}
    (hsq : Theta.IsSegalCovering sq) (a : (colourNerve B).obj (op sq.X₂))
    (b : (colourNerve B).obj (op sq.X₃))
    (w : (colourNerve B).map sq.f₁₂.op a = (colourNerve B).map sq.f₁₃.op b) :
    ∃! x : (colourNerve B).obj (op sq.X₄),
      (colourNerve B).map sq.f₂₄.op x = a ∧ (colourNerve B).map sq.f₃₄.op x = b :=
  existsUnique_comp_vertexMap hsq (B := B) a b w

/-! ### Relations on the vertices -/

/-- The presheaf of binary relations on the vertices, a presheaf of discrete spaces on `Θ₁`. -/
abbrev relationNerve : (Theta 1)ᵒᵖ ⥤ TopCat.{0} where
  obj T := TopCat.discrete.obj (vertices T.unop → vertices T.unop → Bool)
  map f := TopCat.discrete.map (TypeCat.ofHom fun r i j =>
    r (vertexMap f.unop i) (vertexMap f.unop j))

/-- The relation on the vertices `0, 1, 2` that relates `0` to `2` only. -/
def farRelation : relationNerve.obj (op (simplex 2)) :=
  fun (i j : Fin 3) => decide (i = 0 ∧ j = 2)

/-- The empty relation on the vertices of an object of `Θ₁`. -/
def emptyRelation (T : Theta 1) : relationNerve.obj (op T) :=
  fun (_ _ : vertices T) => false

/-- The relation relating `0` to `2` only is not empty. -/
theorem farRelation_ne : farRelation ≠ emptyRelation (simplex 2) := fun h =>
  absurd (congrFun (congrFun h (0 : Fin 3)) (2 : Fin 3)) (by decide)

/-- The relation relating `0` to `2` only restricts to the empty relation on the edge
`{0 < 1}`. -/
theorem map_firstEdge_farRelation :
    relationNerve.map firstEdge.op farRelation = emptyRelation (simplex 1) := by
  funext (i : Fin 2) (j : Fin 2)
  fin_cases i <;> fin_cases j <;> rfl

/-- The relation relating `0` to `2` only restricts to the empty relation on the edge
`{1 < 2}`. -/
theorem map_lastEdge_farRelation :
    relationNerve.map lastEdge.op farRelation = emptyRelation (simplex 1) := by
  funext (i : Fin 2) (j : Fin 2)
  fin_cases i <;> fin_cases j <;> rfl

/-! ### The univalence diagram of `Θ₁` -/

/-- The diagram `[3] ⊃ {0 < 2}, {1 < 3} → [0]` of `Θ₁`, with cone point `[0]`. -/
abbrev univalenceDiagramOne : WithTerminal (WalkingMultispan Theta.univalenceShape) ⥤ Theta 1 :=
  SimplexCategory.univalenceDiagram ⋙ Theta.horizontal 0

/-- A cocone under the diagram `[3] ⊃ {0 < 2}, {1 < 3} → [0]` sends every vertex to one vertex:
the vertices `0, 2` go to one vertex and `1, 3` to another, and `0 ≤ 1 ≤ 2`. -/
theorem cocone_vertex_eq (s : Cocone (WithTerminal.incl ⋙ univalenceDiagramOne))
    (j : WalkingMultispan Theta.univalenceShape)
    (x : vertices ((WithTerminal.incl ⋙ univalenceDiagramOne).obj j)) :
    vertexMap (s.ι.app j) x = vertexMap (s.ι.app (.right (some false))) (0 : Fin 1) := by
  have hf : ∀ (b : Bool) (i : Fin 2), vertexMap (s.ι.app (.right none))
      (⟨2 * i.val + b.toNat, by have := i.isLt; cases b <;> simp <;> omega⟩ : Fin 4) =
        vertexMap (s.ι.app (.left b)) i := fun b i =>
    congrArg (fun φ => vertexMap φ i) (s.w (WalkingMultispan.Hom.fst b))
  have hs : ∀ (b : Bool) (i : Fin 2), vertexMap (s.ι.app (.right (some b))) (0 : Fin 1) =
        vertexMap (s.ι.app (.left b)) i := fun b i =>
    congrArg (fun φ => vertexMap φ i) (s.w (WalkingMultispan.Hom.snd b))
  have h0 := (hf false 0).trans (hs false 0).symm
  have h1 := (hf true 0).trans (hs true 0).symm
  have h2 := (hf false 1).trans (hs false 1).symm
  have h3 := (hf true 1).trans (hs true 1).symm
  have m01 := vertexMap_monotone (s.ι.app (.right none)) (show (0 : Fin 4) ≤ 1 by decide)
  have m12 := vertexMap_monotone (s.ι.app (.right none)) (show (1 : Fin 4) ≤ 2 by decide)
  have hc : vertexMap (s.ι.app (.right (some true))) (0 : Fin 1) =
      vertexMap (s.ι.app (.right (some false))) (0 : Fin 1) :=
    le_antisymm (h1.symm.le.trans (m12.trans h2.le)) (h0.symm.le.trans (m01.trans h1.le))
  have hb : ∀ b : Bool, vertexMap (s.ι.app (.right (some b))) (0 : Fin 1) =
      vertexMap (s.ι.app (.right (some false))) (0 : Fin 1) := fun b => by
    cases b
    exacts [rfl, hc]
  rcases j with b | (_ | b)
  · exact (hs b x).symm.trans (hb b)
  · change vertexMap (s.ι.app (.right none)) (x : Fin 4) = _
    fin_cases x
    exacts [h0, h1.trans hc, h2, h3.trans hc]
  · obtain rfl : x = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact hb b

/-- The diagram `[3] ⊃ {0 < 2}, {1 < 3} → [0]` is a colimit diagram of `Θ₁`. -/
def isColimitUnivalenceDiagramOne : IsColimit (WithTerminal.cocone univalenceDiagramOne) where
  desc s := s.ι.app (.right (some false))
  fac s j := hom_ext_of_vertexMap fun x => (cocone_vertex_eq s j x).symm ▸
    congrArg (vertexMap (s.ι.app (.right (some false)))) (Subsingleton.elim (α := Fin 1) _ _)
  uniq s m hm := hom_ext_of_vertexMap fun x => by
    have h := congrArg (fun φ => vertexMap φ (0 : Fin 1)) (hm (.right (some false)))
    obtain rfl : x = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h

/-- The diagram `[3] ⊃ {0 < 2}, {1 < 3} → [0]` is a univalence diagram of `Θ₁`. -/
theorem isUnivalenceDiagram_one : Theta.IsUnivalenceDiagram 1 univalenceDiagramOne :=
  ⟨⟨isColimitUnivalenceDiagramOne⟩, Or.inl ⟨Iso.refl _⟩⟩

end Canon.Models.NatDeloopingTheta
