/-
Tests for gluing and stabilisation of stable curves.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.Gluing
import Canon.AlgebraicGeometry.Moduli.StableCurve.Topology.Sanity
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ModuliMaps
import Canon.Lemmas.StableMappingClass.Recon.Comparison.ExtraMark
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetLaws

/-!
# Tests for gluing and stabilisation

* isomorphic curves and relabelled curves are gluings of one curve along nothing
  (`isGluing_of_biholomorph`, `isGluing_relabelCurve`);
* two spheres with a node are the gluing of two three-pointed spheres, with the distribution of
  the labels that the separating gluing map uses (`isGluing_twoSpheres`, `leg_glueSep`), and with
  no other distribution (`not_isGluing_twoSpheres`);
* two curves can be glued at a point of each and one curve at two of its points
  (`exists_isGluing_separating`, `exists_isGluing_nonseparating`), and the class of the result
  depends only on the classes of the curves (`mk_eq_of_isGluing`), so the pieces keep their
  complex structure (`exists_not_isGluing_homeomorph`);
* a marked point which is not joined keeps a label (`not_isGluing_forget`);
* the sphere with one node is the self-gluing of the three-pointed sphere
  (`isGluing_nodalSphere`);
* forgetting a point is deleting it when the result is stable (`isStabilisation_fourPointSphere`);
  otherwise the component of the point is contracted to a marked point
  (`isStabilisation_twoSpheres`) or to a node (`isStabilisation_necklace`), and it must be
  (`nodes_eq_zero_of_isStabilisation_twoSpheres`);
* forgetting a point of a smooth curve gives no nodes (`not_isStabilisation_fivePointSphere`);
* every curve has a stabilisation and only one up to isomorphism (`exists_stabilisation`,
  `mk_eq_of_isStabilisation`); each label gives a section (`isStabilisation_of_mk_eq_section`),
  and over a four-pointed sphere lie its points and the four sections (`fibre_fourPointSphere`);
* only a sphere can be contracted (`genus_eq_zero_of_contracts`).
-/

noncomputable section

namespace StableNodalCurve.GluingSanity

open Set Function Topology OnePoint Canon.Models.RiemannSphereOnePoint
  StableNodalCurve.TopologySanity
open scoped Manifold

variable {g n : ℕ}

/-- A curve without nodes has no pairs of branches. -/
theorem nodePairs_eq_empty {C : StableNodalCurve g n} (h : C.nodes = 0) : C.nodePairs = ∅ :=
  range_eq_empty_iff.2 ⟨fun k => (h ▸ k).elim0⟩

/-- A curve without pairs of branches has no nodes. -/
theorem nodes_eq_zero {C : StableNodalCurve g n} (h : C.nodePairs = ∅) : C.nodes = 0 := by
  by_contra h0
  exact (range_eq_empty_iff.1 h).false ⟨0, Nat.pos_of_ne_zero h0⟩

/-- Isomorphic curves are gluings of each other along nothing. -/
theorem isGluing_of_biholomorph {C D : StableNodalCurve g n}
    (e : RiemannSurface.Biholomorph C.carrier D.carrier) (σ : Fin C.nodes ≃ Fin D.nodes)
    (hσ : ∀ k, D.node (σ k) = (e.toEquiv (C.node k).1, e.toEquiv (C.node k).2) ∨
      D.node (σ k) = (e.toEquiv (C.node k).2, e.toEquiv (C.node k).1))
    (hm : ∀ j, D.mark j = e.toEquiv (C.mark j)) :
    D.IsGluing (ι := Unit) (fun _ => C) ∅ fun j => ⟨(), j⟩ := by
  let h : C.carrier ≃ₜ D.carrier :=
    { e.toEquiv with
      continuous_toFun := e.mdifferentiable_toFun.continuous
      continuous_invFun := e.mdifferentiable_invFun.continuous }
  refine ⟨fun p => Or.inl ⟨p.2, rfl⟩, fun _ => e.toEquiv, fun _ => ⟨e.mdifferentiable_toFun, h.isOpenEmbedding⟩,
    ⟨fun p q hpq => Sigma.ext rfl (heq_of_eq (e.toEquiv.injective hpq)),
      fun y => ⟨⟨(), e.toEquiv.symm y⟩, e.toEquiv.apply_symm_apply y⟩⟩, ?_, hm⟩
  have key : ∀ k, s((D.node (σ k)).1, (D.node (σ k)).2) =
      s(e.toEquiv (C.node k).1, e.toEquiv (C.node k).2) := fun k => by
    rcases hσ k with h' | h' <;> rw [h']
    exact Sym2.eq_swap
  rw [image_empty, union_empty, iUnion_const]
  ext z
  simp only [nodePairs, mem_range, mem_image, exists_exists_eq_and, Sym2.map_mk]
  exact ⟨fun ⟨k, hk⟩ => ⟨σ.symm k, by rw [← key, σ.apply_symm_apply, hk]⟩,
    fun ⟨k, hk⟩ => ⟨σ k, (key k).trans hk⟩⟩

/-- The curve `C` with the label `σ i` at its `i`-th marked point. -/
abbrev relabelCurve (C : StableNodalCurve g n) (σ : Equiv.Perm (Fin n)) :
    StableNodalCurve g n where
  carrier := C.carrier
  compactSpace := C.compactSpace
  nodes := C.nodes
  node := C.node
  mark j := C.mark (σ.symm j)
  injective_branch := C.injective_branch
  injective_mark := C.injective_mark.comp σ.symm.injective
  mark_ne_branch j := C.mark_ne_branch _
  connected := C.connected
  genus_eq := C.genus_eq
  stable x hx := by
    rw [Nat.card_congr (σ.symm.subtypeEquiv (p := fun j => C.mark (σ.symm j) ∈ connectedComponent x)
      (q := fun i => C.mark i ∈ connectedComponent x) fun _ => Iff.rfl)]
    exact C.stable x hx

/-- Relabelling is gluing one curve along nothing with permuted labels. -/
theorem isGluing_relabelCurve (C : StableNodalCurve g n) (σ : Equiv.Perm (Fin n)) :
    (relabelCurve C σ).IsGluing (ι := Unit) (fun _ => C) ∅ fun j => ⟨(), σ.symm j⟩ := by
  refine ⟨fun p => Or.inl ⟨σ p.2, Sigma.ext rfl (heq_of_eq (σ.symm_apply_apply p.2))⟩, fun _ => id,
    fun _ => ⟨mdifferentiable_id, IsOpenEmbedding.id⟩,
    ⟨fun p q hpq => Sigma.ext rfl (heq_of_eq hpq), fun y => ⟨⟨(), y⟩, rfl⟩⟩, ?_, fun _ => rfl⟩
  simp [nodePairs, iUnion_const]

/-- Three marked points of the sphere. -/
def threeMarks (i : Fin 3) : OnePoint ℂ :=
  ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞] i

theorem injective_threeMarks : Injective threeMarks := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [threeMarks]

/-- The three-pointed sphere. -/
abbrev threePointSphere : StableNodalCurve 0 3 :=
  pointedSphere threeMarks injective_threeMarks le_rfl

/-- The distribution of four labels on two spheres, two on each. -/
def sepLeg (j : Fin 4) : Σ _ : Bool, Fin 3 :=
  ![⟨false, 0⟩, ⟨false, 1⟩, ⟨true, 0⟩, ⟨true, 1⟩] j

/-- It is the distribution used for the separating gluing map. -/
theorem leg_glueSep : (fun j : Fin 4 => Sum.elim
    (fun a : Fin 2 => (⟨false, a.castSucc⟩ : Σ _ : Bool, Fin 3))
    (fun b : Fin 2 => ⟨true, b.castSucc⟩) (finSumFinEquiv.symm (Fin.cast rfl j))) = sepLeg := by
  decide

/-- The inclusions of the two spheres. -/
def sphereIncl : Bool → OnePoint ℂ → OnePoint ℂ ⊕ OnePoint ℂ
  | false => Sum.inl
  | true => Sum.inr

/-- **Two spheres with a node are the gluing of two three-pointed spheres.** -/
theorem isGluing_twoSpheres : twoSpheres.IsGluing (fun _ : Bool => threePointSphere)
    {s(⟨false, 2⟩, ⟨true, 2⟩)} sepLeg := by
  refine ⟨?_, sphereIncl, fun b => ?_, ⟨?_, ?_⟩, ?_, fun j => ?_⟩
  · simp only [mem_singleton_iff, exists_eq_left, Sym2.mem_iff, mem_range]
    decide
  · cases b
    · exact ⟨ContMDiff.inl.mdifferentiable one_ne_zero, IsOpenEmbedding.inl⟩
    · exact ⟨ContMDiff.inr.mdifferentiable one_ne_zero, IsOpenEmbedding.inr⟩
  · rintro ⟨_ | _, x⟩ ⟨_ | _, y⟩ h <;> simp_all [sphereIncl]
  · rintro (x | x)
    · exact ⟨⟨false, x⟩, rfl⟩
    · exact ⟨⟨true, x⟩, rfl⟩
  · simp [nodePairs, sphereIncl, threeMarks, range_unique]
  · fin_cases j <;> rfl

/-- With the labels distributed otherwise it is not. -/
theorem not_isGluing_twoSpheres : ¬ twoSpheres.IsGluing (fun _ : Bool => threePointSphere)
    {s(⟨false, 2⟩, ⟨true, 2⟩)} ![⟨false, 0⟩, ⟨true, 0⟩, ⟨false, 1⟩, ⟨true, 1⟩] := by
  rintro ⟨-, i, hi, -, -, hm⟩
  have h := (isPreconnected_range (hi false).2.continuous).subset_connectedComponent
    (mem_range_self (threeMarks 0)) (mem_range_self (threeMarks 1))
  rw [component_sum] at h
  have h0 : (twoSphereMark 0).isLeft = true := rfl
  have h2 : (twoSphereMark 2).isLeft = false := rfl
  have e0 : twoSphereMark 0 = i false (threeMarks 0) := hm 0
  have e2 : twoSphereMark 2 = i false (threeMarks 1) := hm 2
  rw [← e0, ← e2] at h
  have h' : (twoSphereMark 2).isLeft = (twoSphereMark 0).isLeft := h
  simp [h0, h2] at h'

/-- Gluing at a pair of points makes a node, so a smooth curve is no such gluing. -/
theorem not_isGluing_fourPointSphere {a : ℂ} (h0 : a ≠ 0) (h1 : a ≠ 1) :
    ¬ (fourPointSphere a h0 h1).IsGluing (fun _ : Bool => threePointSphere)
      {s(⟨false, 2⟩, ⟨true, 2⟩)} sepLeg := by
  rintro ⟨-, i, -, -, hn, -⟩
  rw [nodePairs_eq_empty (C := fourPointSphere a h0 h1) rfl] at hn
  exact ((singleton_nonempty _).image _).ne_empty (union_empty_iff.1 hn.symm).2

/-- Two copies of a curve do not glue to one curve of the same kind. -/
theorem not_isGluing_two_copies : ¬ threePointSphere.IsGluing (fun _ : Bool => threePointSphere)
    ∅ fun j => ⟨false, j⟩ := by
  rintro ⟨-, i, hi, hb, -, -⟩
  have : ∀ b, Surjective (i b) := fun b => range_eq_univ.1
    (IsClopen.eq_univ ⟨(isCompact_range (hi b).2.continuous).isClosed, (hi b).2.isOpen_range⟩
      (range_nonempty _))
  obtain ⟨x, hx⟩ := this true (i false (threeMarks 0))
  simpa using congrArg Sigma.fst (hb.1 (a₁ := ⟨true, x⟩) (a₂ := ⟨false, threeMarks 0⟩) hx)

/-- A marked point is not dropped by gluing: the three-pointed sphere is not the gluing of the
sphere with the points `0`, `1`, `∞`, `2` along nothing. -/
theorem not_isGluing_forget : ¬ threePointSphere.IsGluing (ι := Unit)
    (fun _ => fourPointSphere 2 two_ne_zero (by norm_num)) ∅ fun j => ⟨(), j.castSucc⟩ := by
  rintro ⟨h, -⟩
  rcases h ⟨(), Fin.last 3⟩ with ⟨j, hj⟩ | ⟨z, hz, -⟩
  · exact (Fin.castSucc_lt_last j).ne (eq_of_heq (Sigma.mk.inj hj).2)
  · exact hz

/-- Forgetting a point of a smooth curve is not gluing, though the curves are biholomorphic with
the same first three marked points. -/
theorem exists_not_isGluing_forget : ∃ (C : StableNodalCurve 0 3) (D : StableNodalCurve 0 4)
    (e : RiemannSurface.Biholomorph D.carrier C.carrier), C.nodes = 0 ∧ D.nodes = 0 ∧
      (∀ j, C.mark j = e.toEquiv (D.mark j.castSucc)) ∧
      ¬ C.IsGluing (ι := Unit) (fun _ => D) ∅ fun j => ⟨(), j.castSucc⟩ :=
  ⟨threePointSphere, fourPointSphere 2 two_ne_zero (by norm_num), biholomorphRefl _, rfl, rfl,
    fun j => by fin_cases j <;> rfl, not_isGluing_forget⟩

/-- The marks of `threePointSphere` in the order used for self-gluing. -/
def selfMarks (i : Fin 3) : OnePoint ℂ :=
  ![((1 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ∞] i

theorem injective_selfMarks : Injective selfMarks := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [selfMarks]

/-- **The sphere with one node is the self-gluing of the three-pointed sphere.** -/
theorem isGluing_nodalSphere :
    nodalSphere.IsGluing (ι := Unit) (fun _ => pointedSphere selfMarks injective_selfMarks le_rfl)
      {s(⟨(), (Fin.last 1).castSucc⟩, ⟨(), Fin.last 2⟩)}
      (fun j => ⟨(), j.castSucc.castSucc⟩) := by
  refine ⟨?_, fun _ => id, fun _ => ⟨mdifferentiable_id, IsOpenEmbedding.id⟩,
    ⟨fun p q hpq => Sigma.ext rfl (heq_of_eq hpq), fun y => ⟨⟨(), y⟩, rfl⟩⟩, ?_, fun j => ?_⟩
  · simp only [mem_singleton_iff, exists_eq_left, Sym2.mem_iff, mem_range]
    decide
  · simp [nodePairs, selfMarks, range_unique]
  · fin_cases j; rfl

/-- **Any two curves can be glued** at their last marked points. -/
theorem exists_isGluing_separating {gs ns : Bool → ℕ}
    (Cs : ∀ b, StableNodalCurve (gs b) (ns b + 1)) :
    ∃ C : StableNodalCurve (gs false + gs true) (ns false + ns true),
      C.IsGluing Cs {s(⟨false, Fin.last _⟩, ⟨true, Fin.last _⟩)} fun j =>
        Sum.elim (fun a => ⟨false, a.castSucc⟩) (fun b => ⟨true, b.castSucc⟩)
          (finSumFinEquiv.symm j) :=
  StableMappingClass.Moduli.exists_isGluing
    (StableMappingClass.Moduli.isGluingPattern_sep gs ns rfl rfl) Cs

/-- **Any curve can be glued to itself** at its last two marked points, which adds one to the
genus. -/
theorem exists_isGluing_nonseparating (C₀ : StableNodalCurve g (n + 2)) :
    ∃ C : StableNodalCurve (g + 1) n, C.IsGluing (ι := Unit) (fun _ => C₀)
      {s(⟨(), (Fin.last n).castSucc⟩, ⟨(), Fin.last (n + 1)⟩)}
      fun j => ⟨(), j.castSucc.castSucc⟩ :=
  StableMappingClass.Moduli.exists_isGluing
    (StableMappingClass.Moduli.isGluingPattern_nonsep rfl) fun _ => C₀

/-- **Gluing is a map of moduli spaces**: the class of a gluing depends only on the classes of the
curves glued. -/
theorem mk_eq_of_isGluing : ∀ {g n : ℕ} {ι : Type} {gs ns : ι → ℕ} {C D : StableNodalCurve g n}
    {Cs Ds : ∀ v, StableNodalCurve (gs v) (ns v)} {joins : Set (Sym2 (Σ v, Fin (ns v)))}
    {leg : Fin n → Σ v, Fin (ns v)}, C.IsGluing Cs joins leg → D.IsGluing Ds joins leg →
    (∀ v, Moduli.mk (Cs v) = Moduli.mk (Ds v)) → Moduli.mk C = Moduli.mk D :=
  StableMappingClass.Moduli.mk_eq_of_isGluing

/-- **The pieces keep their complex structure**: a homeomorphism of smooth curves that carries
marked points to marked points does not make one the gluing of the other. -/
theorem exists_not_isGluing_homeomorph : ∃ (C D : StableNodalCurve 0 4)
    (e : C.carrier ≃ₜ D.carrier), C.nodes = 0 ∧ D.nodes = 0 ∧ (∀ j, D.mark j = e (C.mark j)) ∧
      ¬ D.IsGluing (ι := Unit) (fun _ => C) ∅ fun j => ⟨(), j⟩ := by
  have h0 : Complex.I ≠ 0 := Complex.I_ne_zero
  have h1 : Complex.I ≠ 1 := fun h => by simpa using congrArg Complex.re h
  have h0' : -Complex.I ≠ 0 := neg_ne_zero.2 h0
  have h1' : -Complex.I ≠ 1 := fun h => by simpa using congrArg Complex.re h
  refine ⟨fourPointSphere Complex.I h0 h1, fourPointSphere (-Complex.I) h0' h1',
    Complex.conjCLE.toHomeomorph.onePointCongr, rfl, rfl, fun j => by
      fin_cases j <;> simp [fourMarks], fun h => ?_⟩
  exact mk_fourPointSphere_ne h0 h1 h0' h1' (by simp [eq_neg_iff_add_eq_zero, ← two_mul])
    (mk_eq_of_isGluing (isGluing_of_biholomorph (biholomorphRefl _) (Equiv.refl _)
      (fun _ => Or.inl rfl) fun _ => rfl) h fun _ => rfl)

/-- Forgetting a point of a four-pointed sphere deletes it. -/
theorem isStabilisation_fourPointSphere {a : ℂ} (h0 : a ≠ 0) (h1 : a ≠ 1) :
    (fourPointSphere a h0 h1).IsStabilisation threePointSphere := by
  refine ⟨id, mdifferentiable_id, IsOpenEmbedding.id, Or.inl ⟨surjective_id, ?_, fun j => ?_⟩⟩
  · rw [nodePairs_eq_empty (C := fourPointSphere a h0 h1) rfl,
      nodePairs_eq_empty (C := threePointSphere) rfl, image_empty]
  · fin_cases j <;> rfl

/-- The component of a point of the right-hand sphere. -/
theorem component_inr (a : OnePoint ℂ) :
    connectedComponent (Sum.inr a : OnePoint ℂ ⊕ OnePoint ℂ) = range Sum.inr := by
  rw [component_sum]
  ext (b | b) <;> simp

/-- **A sphere left with two special points is contracted to a marked point.** -/
theorem isStabilisation_twoSpheres : twoSpheres.IsStabilisation threePointSphere := by
  refine ⟨Sum.inl, ContMDiff.inl.mdifferentiable one_ne_zero, IsOpenEmbedding.inl,
    Or.inr ⟨range Sum.inr, (component_inr _).symm, genus_component_sum _, ?_, ?_, ?_, ?_⟩⟩
  · refine ncard_eq_three.2 ⟨Sum.inr ((0 : ℂ) : OnePoint ℂ), Sum.inr ((1 : ℂ) : OnePoint ℂ),
      Sum.inr ∞, by simp, by simp, by simp, ?_⟩
    ext x
    simp only [mem_inter_iff, mem_union, mem_range, branchSet, Fin.exists_fin_succ,
      Fin.exists_fin_zero, mem_insert_iff, mem_singleton_iff]
    rcases x with x | x <;> simp [twoSphereMark, eq_comm, or_assoc]
  · rw [compl_range_inr]
  · rw [nodePairs_eq_empty (C := threePointSphere) rfl, image_empty, eq_comm, union_empty_iff]
    constructor
    · refine eq_empty_of_forall_notMem fun z ⟨⟨k, hk⟩, hz⟩ => ?_
      subst hk
      exact hz _ (Sym2.mem_mk_right _ _) ⟨∞, rfl⟩
    · refine eq_empty_of_forall_notMem fun z => ?_
      rintro ⟨a, b, p, q, ⟨p, rfl⟩, ⟨q, rfl⟩, hpq, ha, hb, ⟨k, hk⟩, ⟨l, hl⟩, -⟩
      rw [Sym2.eq_iff] at hk hl
      rcases hk with ⟨-, hk⟩ | ⟨hk, -⟩ <;> rcases hl with ⟨-, hl⟩ | ⟨hl, -⟩ <;>
        simp_all
  · intro j
    fin_cases j
    · exact Or.inl ⟨by simp [twoSphereMark], rfl⟩
    · exact Or.inl ⟨by simp [twoSphereMark], rfl⟩
    · exact Or.inr ⟨⟨_, rfl⟩, Sum.inr ∞, ⟨∞, rfl⟩, 0, rfl⟩

/-- The marks of `necklace`. -/
def necklaceMark (i : Fin 2) : OnePoint ℂ ⊕ OnePoint ℂ :=
  ![Sum.inl ((1 : ℂ) : OnePoint ℂ), Sum.inr ((1 : ℂ) : OnePoint ℂ)] i

/-- The nodes of `necklace`. -/
def necklaceNode (k : Fin 2) : (OnePoint ℂ ⊕ OnePoint ℂ) × (OnePoint ℂ ⊕ OnePoint ℂ) :=
  ![(Sum.inl ((0 : ℂ) : OnePoint ℂ), Sum.inr ((0 : ℂ) : OnePoint ℂ)), (Sum.inl ∞, Sum.inr ∞)] k

/-- Two spheres joined at two points, with a marked point on each: a curve of genus one. -/
abbrev necklace : StableNodalCurve 1 2 where
  carrier := OnePoint ℂ ⊕ OnePoint ℂ
  nodes := 2
  node := necklaceNode
  mark := necklaceMark
  injective_branch := by
    rintro ⟨a, ba⟩ ⟨b, bb⟩ h
    fin_cases a <;> fin_cases b <;> cases ba <;> cases bb <;> simp_all [necklaceNode]
  injective_mark := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [necklaceMark]
  mark_ne_branch i p := by
    obtain ⟨k, b⟩ := p
    fin_cases i <;> fin_cases k <;> cases b <;> simp [necklaceMark, necklaceNode]
  connected := by
    set r : OnePoint ℂ ⊕ OnePoint ℂ → OnePoint ℂ ⊕ OnePoint ℂ → Prop :=
      fun x y => ∃ k, necklaceNode k = (x, y) with hr
    have h1 := isPreconnected_range (continuous_quot_mk (r := r) |>.comp continuous_inl)
    have h2 := isPreconnected_range (continuous_quot_mk (r := r) |>.comp continuous_inr)
    have heq : Quot.mk r (Sum.inl ∞) = Quot.mk r (Sum.inr ∞) := Quot.sound ⟨1, rfl⟩
    have hu : range (Quot.mk r ∘ Sum.inl) ∪ range (Quot.mk r ∘ Sum.inr) = univ := by
      refine eq_univ_of_forall fun q => ?_
      obtain ⟨a | a, rfl⟩ := Quot.exists_rep q
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨a, rfl⟩
    exact {
      toPreconnectedSpace := ⟨hu ▸ h1.union _ ⟨∞, rfl⟩ ⟨∞, heq.symm⟩ h2⟩
      toNonempty := ⟨Quot.mk r (Sum.inl ∞)⟩ }
  genus_eq := by
    have := twoSpheres.genus_eq
    dsimp only at this
    omega
  stable x _ := by
    rw [genus_component_sum]
    refine le_trans (show 3 ≤ 1 + 2 by norm_num) (Nat.add_le_add
      (Nat.card_pos_iff.2 ⟨?_, inferInstance⟩) (Finite.one_lt_card_iff_nontrivial.2 ?_))
    · rcases x with a | a
      · exact ⟨⟨0, by rw [component_sum]; rfl⟩⟩
      · exact ⟨⟨1, by rw [component_sum]; rfl⟩⟩
    · rcases x with a | a
      · exact ⟨⟨(0, false), by rw [component_sum]; rfl⟩, ⟨(1, false), by rw [component_sum]; rfl⟩,
          by simp⟩
      · exact ⟨⟨(0, true), by rw [component_sum]; rfl⟩, ⟨(1, true), by rw [component_sum]; rfl⟩,
          by simp⟩

/-- **A sphere left between two branches is contracted to a node.** -/
theorem isStabilisation_necklace : necklace.IsStabilisation nodalSphere := by
  refine ⟨Sum.inl, ContMDiff.inl.mdifferentiable one_ne_zero, IsOpenEmbedding.inl,
    Or.inr ⟨range Sum.inr, (component_inr _).symm, genus_component_sum _, ?_, ?_, ?_, ?_⟩⟩
  · refine ncard_eq_three.2 ⟨Sum.inr ((0 : ℂ) : OnePoint ℂ), Sum.inr ((1 : ℂ) : OnePoint ℂ),
      Sum.inr ∞, by simp, by simp, by simp, ?_⟩
    ext x
    simp only [mem_inter_iff, mem_union, mem_range, branchSet, Fin.exists_fin_succ,
      Fin.exists_fin_zero, mem_insert_iff, mem_singleton_iff]
    rcases x with x | x <;> simp [necklaceMark, necklaceNode, eq_comm, or_comm, or_left_comm, or_assoc]
  · rw [compl_range_inr]
  · ext z
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact Or.inr ⟨_, _, Sum.inr ((0 : ℂ) : OnePoint ℂ), Sum.inr ∞, ⟨_, rfl⟩, ⟨_, rfl⟩, by simp,
        by simp [necklaceNode], by simp [necklaceNode], ⟨0, rfl⟩, ⟨1, rfl⟩, rfl⟩
    · rintro (⟨⟨k, hk⟩, hz⟩ | ⟨a, b, p, q, ⟨p, rfl⟩, ⟨q, rfl⟩, hpq, ha, hb, ⟨k, hk⟩, ⟨l, hl⟩, rfl⟩)
      · subst hk
        refine absurd ?_ (hz _ (Sym2.mem_mk_right _ _))
        fin_cases k <;> exact ⟨_, rfl⟩
      · refine ⟨_, ⟨0, rfl⟩, ?_⟩
        rw [Sym2.eq_iff] at hk hl
        fin_cases k <;> fin_cases l <;> simp [necklaceNode] at hk hl <;>
          rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [Sym2.eq_swap] <;>
            obtain ⟨rfl, rfl⟩ := hl <;> simp_all
  · intro j
    fin_cases j
    exact Or.inl ⟨by simp [necklaceMark], rfl⟩

/-- Forgetting a point of a smooth curve gives a smooth curve. -/
theorem nodes_eq_zero_of_isStabilisation {C' : StableNodalCurve g (n + 1)}
    {C : StableNodalCurve g n} (h : C'.nodes = 0) (hs : C'.IsStabilisation C) : C.nodes = 0 := by
  obtain ⟨i, -, -, ⟨-, hn, -⟩ | ⟨P, -, -, -, -, hn, -⟩⟩ := hs
  · rw [nodePairs_eq_empty h] at hn
    exact nodes_eq_zero (image_eq_empty.1 hn.symm)
  · refine nodes_eq_zero (image_eq_empty.1 (hn.trans (union_empty_iff.2 ⟨?_, ?_⟩)))
    · exact eq_empty_of_forall_notMem fun z hz => by
        simpa [nodePairs_eq_empty h] using hz.1
    · exact eq_empty_of_forall_notMem fun z ⟨a, b, p, q, _, _, _, _, _, ha, _⟩ => by
        simp [nodePairs_eq_empty h] at ha

/-- Five marked points of the sphere. -/
def fiveMarks (i : Fin 5) : OnePoint ℂ :=
  ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞, ((-1 : ℂ) : OnePoint ℂ),
    ((2 : ℂ) : OnePoint ℂ)] i

theorem injective_fiveMarks : Injective fiveMarks := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [fiveMarks] <;> norm_num at h

/-- A smooth curve does not stabilise to a nodal one. -/
theorem not_isStabilisation_fivePointSphere :
    ¬ (pointedSphere fiveMarks injective_fiveMarks (by norm_num)).IsStabilisation twoSpheres :=
  fun h => one_ne_zero (nodes_eq_zero_of_isStabilisation rfl h)

/-- **The sphere left unstable has to be contracted.** -/
theorem nodes_eq_zero_of_isStabilisation_twoSpheres {C : StableNodalCurve 0 3}
    (hs : twoSpheres.IsStabilisation C) : C.nodes = 0 := by
  obtain ⟨i, -, hi, ⟨hsur, hn, hm⟩ | ⟨P, hP, -, -, -, hn, -⟩⟩ := hs
  · exfalso
    let e : C.carrier ≃ₜ OnePoint ℂ ⊕ OnePoint ℂ :=
      (IsOpenEmbedding.toIsEmbedding hi).toHomeomorphOfSurjective hsur
    obtain ⟨x, hx⟩ := hsur (Sum.inr ((1 : ℂ) : OnePoint ℂ))
    have hcomp : i '' connectedComponent x = range Sum.inr := by
      have := e.image_connectedComponentIn (x := x) (mem_univ _)
      rw [image_univ, EquivLike.range_eq_univ, connectedComponentIn_univ,
        connectedComponentIn_univ] at this
      exact this.trans ((congrArg connectedComponent hx).trans (component_inr _))
    have hg : Surface.genus (connectedComponent x) = 0 := by
      refine (surface_genus_congr ((e.image (connectedComponent x)).trans
        (Homeomorph.setCongr (t := connectedComponent (i x)) ?_))).trans (genus_component_sum _)
      rw [hx, component_inr]
      exact hcomp
    have h := C.stable x (by omega)
    have hA : Nat.card {j // C.mark j ∈ connectedComponent x} ≤ 1 := by
      rw [Finite.card_le_one_iff_subsingleton]
      refine ⟨fun ⟨j, hj⟩ ⟨k, hk⟩ => Subtype.ext ?_⟩
      have key : ∀ j, C.mark j ∈ connectedComponent x → j = 2 := fun j hj => by
        have h2 : twoSphereMark j.castSucc ∈ range Sum.inr :=
          by
          rw [show twoSphereMark j.castSucc = i (C.mark j) from hm j, ← hcomp]
          exact mem_image_of_mem i hj
        fin_cases j <;> simp_all [twoSphereMark]
      exact (key j hj).trans (key k hk).symm
    have hB : Nat.card {p : Fin C.nodes × Bool //
        (if p.2 then (C.node p.1).2 else (C.node p.1).1) ∈ connectedComponent x} ≤ 1 := by
      rw [Finite.card_le_one_iff_subsingleton]
      refine ⟨fun ⟨p, hp⟩ ⟨q, hq⟩ => Subtype.ext (C.injective_branch (hi.injective ?_))⟩
      have key : ∀ p : Fin C.nodes × Bool, (if p.2 then (C.node p.1).2 else (C.node p.1).1) ∈
          connectedComponent x → i (if p.2 then (C.node p.1).2 else (C.node p.1).1) =
            Sum.inr ∞ := fun p hp => by
        obtain ⟨c, hc⟩ := hcomp ▸ mem_image_of_mem i hp
        have hz : Sym2.map i s((C.node p.1).1, (C.node p.1).2) ∈ twoSpheres.nodePairs :=
          hn ▸ mem_image_of_mem _ ⟨p.1, rfl⟩
        obtain ⟨k, hk⟩ := hz
        rw [Sym2.map_mk, Sym2.eq_iff] at hk
        rw [Subsingleton.elim k 0] at hk
        rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases hb : p.2 <;> simp_all <;>
          exact absurd (hc.trans h1.symm) Sum.inr_ne_inl
      exact (key p hp).trans (key q hq).symm
    omega
  · change P = connectedComponent (Sum.inr ((1 : ℂ) : OnePoint ℂ) : OnePoint ℂ ⊕ OnePoint ℂ) at hP
    rw [component_inr] at hP
    refine nodes_eq_zero (image_eq_empty.1 (hn.trans (union_empty_iff.2 ⟨?_, ?_⟩)))
    · refine eq_empty_of_forall_notMem fun z ⟨⟨k, hk⟩, hz⟩ => ?_
      subst hk
      exact hz _ (Sym2.mem_mk_right _ _) (hP ▸ ⟨∞, rfl⟩)
    · refine eq_empty_of_forall_notMem fun z => ?_
      rintro ⟨a, b, p, q, hp, hq, hpq, ha, hb, ⟨k, hk⟩, ⟨l, hl⟩, -⟩
      rw [hP] at hp hq ha hb
      obtain ⟨p, rfl⟩ := hp
      obtain ⟨q, rfl⟩ := hq
      rw [Sym2.eq_iff] at hk hl
      rcases hk with ⟨-, hk⟩ | ⟨hk, -⟩ <;> rcases hl with ⟨-, hl⟩ | ⟨hl, -⟩ <;>
        simp_all

/-- Gluing keeps the nodes of the curves glued. -/
theorem exists_isGluing_nodes : ∃ C : StableNodalCurve 1 1,
    C.IsGluing (ι := Unit) (fun _ => C) ∅ (fun j => ⟨(), j⟩) ∧ 0 < C.nodes :=
  ⟨nodalSphere, isGluing_of_biholomorph (biholomorphRefl _) (Equiv.refl _) (fun _ => Or.inl rfl)
    (fun _ => rfl), one_pos⟩

/-- Stabilisation may change the number of nodes. -/
theorem exists_isStabilisation_nodes : ∃ (C' : StableNodalCurve 0 4) (C : StableNodalCurve 0 3),
    C'.IsStabilisation C ∧ C.nodes ≠ C'.nodes :=
  ⟨twoSpheres, threePointSphere, isStabilisation_twoSpheres, zero_ne_one⟩

/-! ### Stabilisation as a map -/

section StabilisationMap

open StableMappingClass.Moduli StableMappingClass.Recon

/-- Being a stabilisation depends on the class of the stabilised curve only. -/
theorem isStabilisation_of_mk_eq {C' : StableNodalCurve g (n + 1)} {C D : StableNodalCurve g n}
    (h : C'.IsStabilisation C) (hCD : Moduli.mk C = Moduli.mk D) : C'.IsStabilisation D := by
  obtain ⟨e, hP, hm⟩ := mk_eq_mk_iff.1 hCD
  refine isStabilisation_map h (Equiv.refl _) (biholRefl _) ?_ (fun j => ?_) e hP fun j => hm j
  · exact (image_congr' fun z => congrFun Sym2.map_id' z).trans (image_id' _)
  · refine congrArg C'.mark ?_
    rw [← extendPerm_symm, Equiv.refl_symm]
    induction j using Fin.lastCases with
    | last => rw [extendPerm_last]
    | cast j => rw [extendPerm_castSucc, Equiv.refl_apply]

/-- **Every curve has a stabilisation**, for `2 < 2 g + n`, so when there are curves with `n`
points. -/
theorem exists_stabilisation (h : 2 < 2 * g + n) (C' : StableNodalCurve g (n + 1)) :
    ∃ C : StableNodalCurve g n, C'.IsStabilisation C :=
  StableMappingClass.Moduli.exists_isStabilisation h C'

/-- **The stabilisation is unique up to isomorphism**, and depends on the class of the curve
only: forgetting the last point is a map of the spaces of stable curves. -/
theorem mk_eq_of_isStabilisation {C' D' : StableNodalCurve g (n + 1)}
    {C D : StableNodalCurve g n} (hC : C'.IsStabilisation C) (hD : D'.IsStabilisation D)
    (h : Moduli.mk C' = Moduli.mk D') : Moduli.mk C = Moduli.mk D :=
  mk_eq_mk_iff.2 (isomorphic_of_isStabilisation h hC hD)

/-- **The sections**: for each label `j` the curve with a three-pointed sphere glued at its point
`j`, the labels `j` and the new one on the sphere, stabilises to the curve. -/
theorem isStabilisation_of_mk_eq_section {m : ℕ} (h : 2 < 2 * g + (m + 1)) (j : Fin (m + 1))
    (q : StableNodalCurve.Moduli 0 3) (C : StableNodalCurve g (m + 1))
    {C' : StableNodalCurve g (m + 2)} (hC' : Moduli.mk C' = moduliSection g j q (.mk C)) :
    C'.IsStabilisation C := by
  obtain ⟨C₁, hC₁⟩ := exists_stabilisation h C'
  refine isStabilisation_of_mk_eq hC₁ ?_
  rw [← forgetClass_eq h hC₁, hC', forgetClass_moduliSection h j q]

/-- **The fibre over a four-pointed sphere** is the sphere itself: a five-pointed curve that
stabilises to it is the sphere with one more point, or lies on one of the four sections. -/
theorem fibre_fourPointSphere {a : ℂ} (h0 : a ≠ 0) (h1 : a ≠ 1) {C' : StableNodalCurve 0 5}
    (h : C'.IsStabilisation (fourPointSphere a h0 h1)) (q : StableNodalCurve.Moduli 0 3) :
    (∃ y, IsPresented C' ∅ (Fin.snoc (fourPointSphere a h0 h1).mark y)) ∨
      ∃ j, Moduli.mk C' ∈ range (moduliSection 0 (m := 3) j q) :=
  exists_isPresented_or_mem_range_section (m := 3) (by norm_num) h rfl q

/-- Every point of the sphere off the four points is in that fibre. -/
theorem exists_mem_fibre_fourPointSphere {a : ℂ} (h0 : a ≠ 0) (h1 : a ≠ 1)
    {x : OnePoint ℂ} (hx : x ∉ range (fourPointSphere a h0 h1).mark) :
    ∃ C' : StableNodalCurve 0 5, C'.nodes = 0 ∧ C'.IsStabilisation (fourPointSphere a h0 h1) ∧
      IsPresented C' ∅ (Fin.snoc (fourPointSphere a h0 h1).mark x) := by
  obtain ⟨D, hD0, hD, -⟩ := exists_presented_extraMark (m := 3) (C := fourPointSphere a h0 h1)
    rfl hx (by norm_num)
  exact ⟨D, hD0, isStabilisation_of_presented_extraMark (m := 3) rfl hD, hD⟩

/-- The normalisation of a stable curve is not empty. -/
theorem carrier_nonempty (C : StableNodalCurve g n) : Nonempty C.carrier :=
  let ⟨q⟩ := C.connected.toNonempty
  ⟨q.out⟩

/-- The genera and the numbers of components of two open summands add up. -/
theorem sum_genus_and_card_of_embeddings {U W Y : Type} [TopologicalSpace U] [TopologicalSpace W]
    [TopologicalSpace Y] [Finite (ConnectedComponents U)] [Finite (ConnectedComponents W)]
    {f : U → Y} {h : W → Y} (hf : IsOpenEmbedding f) (hh : IsOpenEmbedding h)
    (hb : Bijective (Sum.elim f h)) :
    (∑ᶠ K : ConnectedComponents Y, Surface.genus {y // ConnectedComponents.mk y = K}) =
        (∑ᶠ K : ConnectedComponents U, Surface.genus {x // ConnectedComponents.mk x = K}) +
          (∑ᶠ K : ConnectedComponents W, Surface.genus {x // ConnectedComponents.mk x = K}) ∧
      Nat.card (ConnectedComponents Y) =
        Nat.card (ConnectedComponents U) + Nat.card (ConnectedComponents W) := by
  let X : Bool → Type := fun b => cond b W U
  let tX : ∀ b, TopologicalSpace (X b) := fun b =>
    match b with
    | true => ‹TopologicalSpace W›
    | false => ‹TopologicalSpace U›
  let j : ∀ b, X b → Y := fun b =>
    match b with
    | true => h
    | false => f
  have hje : ∀ b, IsOpenEmbedding (j b) := fun b =>
    match b with
    | true => hh
    | false => hf
  have : ∀ b, Finite (ConnectedComponents (X b)) := fun b =>
    match b with
    | true => ‹Finite (ConnectedComponents W)›
    | false => ‹Finite (ConnectedComponents U)›
  have hjb : Bijective fun p : Σ b, X b => j p.1 p.2 := by
    let e : (Σ b, X b) ≃ U ⊕ W :=
      { toFun := fun p => match p with
          | ⟨true, w⟩ => Sum.inr w
          | ⟨false, u⟩ => Sum.inl u
        invFun := Sum.elim (fun u => ⟨false, u⟩) fun w => ⟨true, w⟩
        left_inv := by rintro ⟨_ | _, x⟩ <;> rfl
        right_inv := by rintro (x | x) <;> rfl }
    convert hb.comp e.bijective using 1
    funext ⟨b, x⟩
    cases b <;> rfl
  obtain ⟨hs, hc⟩ := sum_genus_and_card_of_partition hje hjb
  rw [Fintype.sum_bool, add_comm] at hs hc
  exact ⟨hs, hc⟩

/-- **Only a sphere can be contracted.** The genus clause follows from the other clauses, as the
two curves have the same genus: a component of higher genus with three special points cannot be
removed. -/
theorem genus_eq_zero_of_contracts {C' : StableNodalCurve g (n + 1)} {C : StableNodalCurve g n}
    {i : C.carrier → C'.carrier} (hi : IsOpenEmbedding i)
    (hc : ((range C'.mark ∪ C'.branchSet) ∩
      connectedComponent (C'.mark (Fin.last n))).ncard = 3)
    (hr : range i = (connectedComponent (C'.mark (Fin.last n)))ᶜ)
    (hn : Sym2.map i '' C.nodePairs =
      stabilisedPairs C' (connectedComponent (C'.mark (Fin.last n)))) :
    Surface.genus (connectedComponent (C'.mark (Fin.last n))) = 0 := by
  set P := connectedComponent (C'.mark (Fin.last n)) with hP
  have := C.compactSpace
  have := C'.compactSpace
  have hfin : C'.nodePairs.Finite := finite_range _
  set A := {z ∈ C'.nodePairs | ∀ p ∈ z, p ∉ P} with hA
  set M := {z ∈ C'.nodePairs | ∃ p ∈ z, p ∈ P} with hM
  set B := {z | ∃ a b p q, p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ a ∉ P ∧ b ∉ P ∧
      s(a, p) ∈ C'.nodePairs ∧ s(b, q) ∈ C'.nodePairs ∧ z = s(a, b)} with hB
  have hMfin : M.Finite := hfin.subset (fun _ h => h.1)
  have hAfin : A.Finite := hfin.subset (fun _ h => h.1)
  have hN : C'.nodes = A.ncard + M.ncard := by
    have hunion : C'.nodePairs = A ∪ M := by
      ext z
      simp only [hA, hM, mem_union, mem_ofPred_eq]
      refine ⟨fun hz => ?_, fun hz => hz.elim And.left And.left⟩
      by_cases h : ∃ p ∈ z, p ∈ P
      · exact Or.inr ⟨hz, h⟩
      · exact Or.inl ⟨hz, fun p hp hpP => h ⟨p, hp, hpP⟩⟩
    rw [← StableMappingClass.Moduli.ncard_nodePairs, hunion, ncard_union_eq
      (disjoint_left.2 fun z hz hz' => let ⟨p, hp, hpP⟩ := hz'.2; hz.2 p hp hpP) hAfin hMfin]
  have hBA : C.nodes ≤ A.ncard + B.ncard := by
    rw [← StableMappingClass.Moduli.ncard_nodePairs,
      ← ncard_image_of_injective _ (Sym2.map.injective hi.injective), hn]
    exact ncard_union_le _ _
  have hM1 : 1 ≤ M.ncard := by
    rw [Nat.one_le_iff_ne_zero, Ne, ncard_eq_zero hMfin]
    intro hM0
    have hu := (genus_eq_of_component_closed C' (x := C'.mark (Fin.last n))
      fun z hz p hp hpP => absurd (show z ∈ M from ⟨hz, p, hp, hpP⟩) (hM0 ▸ notMem_empty z)).2
    obtain ⟨c⟩ := carrier_nonempty C
    have : i c ∈ Pᶜ := hr.subset ⟨c, rfl⟩
    exact this (hu.superset (mem_univ _))
  have hsp : (otherSpecial C').ncard = 2 := by
    rw [ncard_special_eq] at hc
    omega
  have hBM : B.ncard + 1 ≤ M.ncard := by
    rcases B.eq_empty_or_nonempty with hB0 | ⟨z₀, a, b, p, q, hp, hq, hpq, ha, hb, hap, hbq, -⟩
    · rw [hB0, ncard_empty]
      omega
    have hmem : ∀ {a p}, p ∈ P → s(a, p) ∈ C'.nodePairs → p ∈ otherSpecial C' := fun hp hap =>
      ⟨Or.inr (mem_branchSet_iff.2 ⟨_, hap, Sym2.mem_mk_right _ _⟩), hp⟩
    have hpair : otherSpecial C' = {p, q} :=
      (eq_of_subset_of_ncard_le (by
        rintro x (rfl | rfl)
        exacts [hmem hp hap, hmem hq hbq]) (by rw [ncard_pair hpq, hsp])
        (((finite_range _).union (finite_branchSet _)).inter_of_left _)).symm
    have hB1 : B ⊆ {s(a, b)} := by
      rintro z ⟨a', b', p', q', hp', hq', hpq', -, -, hap', hbq', rfl⟩
      rcases hpair.subset (hmem hp' hap') with rfl | rfl <;>
        rcases hpair.subset (hmem hq' hbq') with rfl | rfl
      · exact absurd rfl hpq'
      · rw [eq_of_pairs hap' hap, eq_of_pairs hbq' hbq]; rfl
      · rw [eq_of_pairs hap' hbq, eq_of_pairs hbq' hap, Sym2.eq_swap]; rfl
      · exact absurd rfl hpq'
    have h2 : 2 ≤ M.ncard := by
      refine le_trans ?_ (ncard_le_ncard (s := {s(a, p), s(b, q)}) ?_ hMfin)
      · rw [ncard_pair]
        intro he
        rcases Sym2.eq_iff.1 he with ⟨-, h⟩ | ⟨h, -⟩
        exacts [hpq h, ha (h ▸ hq)]
      · rintro z (rfl | rfl)
        exacts [⟨hap, p, Sym2.mem_mk_right _ _, hp⟩, ⟨hbq, q, Sym2.mem_mk_right _ _, hq⟩]
    have := (ncard_le_ncard hB1).trans (ncard_singleton _).le
    omega
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  have : Finite (ConnectedComponents C.carrier) := inferInstance
  have : ConnectedSpace P := Subtype.connectedSpace isConnected_connectedComponent
  have hPo : IsOpen P := (isClopen_component C' _).2
  have hjb : Bijective (Sum.elim i ((↑) : P → C'.carrier)) := by
    refine ⟨hi.injective.sumElim Subtype.val_injective fun x y h =>
      hr.subset ⟨x, rfl⟩ (h ▸ y.2), fun y => ?_⟩
    by_cases hy : y ∈ P
    · exact ⟨Sum.inr ⟨y, hy⟩, rfl⟩
    · obtain ⟨x, hx⟩ := hr.superset hy
      exact ⟨Sum.inl x, hx⟩
  obtain ⟨hs, hcard⟩ := sum_genus_and_card_of_embeddings hi hPo.isOpenEmbedding_subtypeVal hjb
  obtain ⟨hsP, hcP⟩ := sum_genus_of_connected (X := P)
  have h' := C'.genus_eq
  have hC := C.genus_eq
  rw [hs, hcard, hsP, hcP] at h'
  omega

end StabilisationMap

end StableNodalCurve.GluingSanity

end
