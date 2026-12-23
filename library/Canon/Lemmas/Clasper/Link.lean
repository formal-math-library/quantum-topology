/-
First properties of links with arc components and of their equivalence; constructions of such
links, and the comparison of their equivalence with isotopy of closed links.
-/
import Canon.Clasper.Link
import Canon.Lemmas.Clasper.Interval
import Canon.Lemmas.Clasper.Thickened
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Links with arcs: first properties and constructions

Membership in the image, the position of the end points, which are the points of the pattern, and
the fact that equivalence of links (ambient isotopy relative to the end points) is an equivalence
relation.

## Constructions

* `Clasper.Link.ofGraphLink`: the link in `X × [0, 1]` whose arcs are graphs over the interval
  and whose circles are those of a closed link in the interior; `Clasper.Link.ofGraph` is the
  case without circles.
* `Clasper.Link.ofLink`: a closed link in a manifold without boundary, as a link without arcs.
* `Clasper.Link.equivalent_iff_isotopic_toLink`: for links without arcs in a finite-dimensional
  real normed space, equivalence is isotopy of the closed links.
-/

open scoped Manifold ContDiff

namespace Clasper

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c : ℕ}
  {P : Fin a × Bool → M}

/-- A point lies on a link exactly when an arc or a circle component passes through it. -/
theorem mem_carrier {γ : Link I M P c} {x : M} :
    x ∈ γ.carrier ↔ (∃ i t, γ.arc i t = x) ∨ ∃ j s, γ.toFun j s = x := by
  simp only [carrier, Knot.Link.carrier, Set.mem_union, Set.mem_iUnion, Set.mem_range]

/-- The points of the arcs lie on the link. -/
theorem arc_mem_carrier (γ : Link I M P c) (i : Fin a) (t : Set.Icc (0 : ℝ) 1) :
    γ.arc i t ∈ γ.carrier := mem_carrier.2 (Or.inl ⟨i, t, rfl⟩)

/-- The points of the circle components lie on the link. -/
theorem circle_mem_carrier (γ : Link I M P c) (j : Fin c) (s : ℝ) :
    γ.toFun j s ∈ γ.carrier := mem_carrier.2 (Or.inr ⟨j, s, rfl⟩)

/-- The end point labelled `(i, false)` is the initial point of the `i`-th arc. -/
theorem endPoint_false (γ : Link I M P c) (i : Fin a) :
    γ.endPoint (i, false) = γ.arc i (0 : unitInterval) := rfl

/-- The end point labelled `(i, true)` is the final point of the `i`-th arc. -/
theorem endPoint_true (γ : Link I M P c) (i : Fin a) :
    γ.endPoint (i, true) = γ.arc i (1 : unitInterval) := rfl

/-- The end points of a link lie on the link. -/
theorem endPoint_mem_carrier (γ : Link I M P c) (e : Fin a × Bool) :
    γ.endPoint e ∈ γ.carrier := γ.arc_mem_carrier _ _

/-- The end points of a link lie on the boundary of the manifold. -/
theorem endPoint_mem_boundary (γ : Link I M P c) (e : Fin a × Bool) :
    γ.endPoint e ∈ I.boundary M := by
  obtain ⟨i, b⟩ := e
  cases b
  · exact (γ.arc_mem_boundary_iff i _).2 (Or.inl rfl)
  · exact (γ.arc_mem_boundary_iff i _).2 (Or.inr rfl)

/-- A point of an arc is an interior point of the manifold exactly when it is not an end point
of the arc. -/
theorem arc_mem_interior_iff (γ : Link I M P c) (i : Fin a) (t : Set.Icc (0 : ℝ) 1) :
    γ.arc i t ∈ I.interior M ↔ 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  rw [← ModelWithCorners.compl_boundary, Set.mem_compl_iff, γ.arc_mem_boundary_iff i t]
  have h0 := t.2.1
  have h1 := t.2.2
  constructor
  · intro h
    exact ⟨lt_of_le_of_ne h0 fun h' => h (Or.inl h'.symm),
      lt_of_le_of_ne h1 fun h' => h (Or.inr h')⟩
  · rintro ⟨h2, h3⟩ (h | h)
    · exact absurd h h2.ne'
    · exact absurd h h3.ne

/-- The `2a` end points of a link with `a` arcs are pairwise distinct. -/
theorem endPoint_injective (γ : Link I M P c) : Function.Injective γ.endPoint := by
  rintro ⟨i, b⟩ ⟨i', b'⟩ h
  obtain ⟨rfl, ht⟩ := γ.arc_injective h
  have hb : b = b' := by
    cases b <;> cases b' <;> first | rfl | (exfalso; simpa using congrArg Subtype.val ht)
  rw [hb]

/-- The points of the pattern of a link lie on the boundary of the manifold. -/
theorem pattern_mem_boundary (γ : Link I M P c) (e : Fin a × Bool) : P e ∈ I.boundary M := by
  rw [← γ.endPoint_eq e]
  exact γ.endPoint_mem_boundary e

/-- The pattern of a link is injective: it embeds the `2a` end points of the intervals. -/
theorem pattern_injective (γ : Link I M P c) : Function.Injective P := by
  intro e e' h
  rw [← γ.endPoint_eq e, ← γ.endPoint_eq e'] at h
  exact γ.endPoint_injective h

/-- A link meets the boundary of the manifold exactly in its end points. -/
theorem carrier_inter_boundary (γ : Link I M P c) :
    γ.carrier ∩ I.boundary M = Set.range γ.endPoint := by
  ext x
  constructor
  · rintro ⟨hx, hb⟩
    rcases mem_carrier.1 hx with ⟨i, t, rfl⟩ | ⟨j, s, rfl⟩
    · rcases (γ.arc_mem_boundary_iff i t).1 hb with h | h
      · exact ⟨(i, false), congrArg (γ.arc i) (Subtype.ext h.symm)⟩
      · exact ⟨(i, true), congrArg (γ.arc i) (Subtype.ext h.symm)⟩
    · exact absurd hb ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (γ.circle_mem_interior j s))
  · rintro ⟨e, rfl⟩
    exact ⟨γ.endPoint_mem_carrier e, γ.endPoint_mem_boundary e⟩

/-- A link in a manifold without boundary has no arc components. -/
theorem arcs_eq_zero_of_boundaryless [BoundarylessManifold I M] (γ : Link I M P c) : a = 0 := by
  by_contra h
  have hb := γ.endPoint_mem_boundary (⟨0, Nat.pos_of_ne_zero h⟩, false)
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
  exact hb

/-- Each arc of a link is continuous. -/
theorem continuous_arc (γ : Link I M P c) (i : Fin a) : Continuous (γ.arc i) :=
  (γ.arc_contMDiff i).continuous

/-! ### Equivalence of links -/

/-- Every link is equivalent to itself. -/
theorem Equivalent.refl (γ : Link I M P c) : γ.Equivalent γ :=
  ⟨fun _ => Diffeomorph.refl I M ∞, contMDiff_snd, rfl, fun _ _ => rfl,
    fun _ => ⟨Diffeomorph.refl _ _ _, rfl, fun _ => rfl⟩,
    fun _ => ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl⟩⟩

/-- Equivalence of links is symmetric. -/
theorem Equivalent.symm {γ γ' : Link I M P c} (h : γ.Equivalent γ') : γ'.Equivalent γ := by
  obtain ⟨ψ, hsm, h0, hfix, harc, hcirc⟩ := h
  have hfix' : ∀ e, (ψ 1).symm (P e) = P e := fun e => by
    conv_lhs => rw [← hfix 1 e]
    exact (ψ 1).symm_apply_apply _
  refine ⟨fun t => (ψ 1).symm.trans (ψ (1 - t)), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M => ((1 : ℝ) - p.1, (ψ 1).symm p.2)) :=
      (((contDiff_const.sub contDiff_id).contMDiff (f := fun x : ℝ => (1 : ℝ) - x)).comp
        contMDiff_fst).prodMk ((ψ 1).symm.contMDiff.comp contMDiff_snd)
    exact hsm.comp h1
  · ext x
    simp
  · intro t e
    change ψ (1 - t) ((ψ 1).symm (P e)) = P e
    rw [hfix', hfix]
  · intro i
    obtain ⟨φ, hφ0, hφ⟩ := harc i
    refine ⟨φ.symm, ?_, fun t => ?_⟩
    · conv_lhs => rw [← hφ0]
      exact φ.symm_apply_apply _
    · change γ.arc i t = ψ (1 - 1) ((ψ 1).symm (γ'.arc i (φ.symm t)))
      rw [hφ, Diffeomorph.apply_symm_apply, Diffeomorph.symm_apply_apply, sub_self, h0]
      rfl
  · intro j
    obtain ⟨φ, hφp, hφ⟩ := hcirc j
    refine ⟨φ.symm, fun s => ?_, fun s => ?_⟩
    · have h := hφp (φ.symm s)
      rw [φ.apply_symm_apply] at h
      rw [← h, φ.symm_apply_apply]
    · change γ.toFun j s = ψ (1 - 1) ((ψ 1).symm (γ'.toFun j (φ.symm s)))
      rw [hφ, Diffeomorph.apply_symm_apply, Diffeomorph.symm_apply_apply, sub_self, h0]
      rfl

/-- Equivalence of links is transitive. -/
theorem Equivalent.trans {γ γ' γ'' : Link I M P c} (h : γ.Equivalent γ')
    (h' : γ'.Equivalent γ'') : γ.Equivalent γ'' := by
  obtain ⟨ψ, hsm, h0, hfix, harc, hcirc⟩ := h
  obtain ⟨ψ', hsm', h0', hfix', harc', hcirc'⟩ := h'
  refine ⟨fun t => (ψ t).trans (ψ' t), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M => (p.1, ψ p.1 p.2)) := contMDiff_fst.prodMk hsm
    exact hsm'.comp h1
  · change (ψ 0).trans (ψ' 0) = Diffeomorph.refl I M ∞
    rw [h0, h0']
    rfl
  · intro t e
    change ψ' t (ψ t (P e)) = P e
    rw [hfix, hfix']
  · intro i
    obtain ⟨φ, hφ0, hφ⟩ := harc i
    obtain ⟨φ', hφ0', hφ'⟩ := harc' i
    refine ⟨φ'.trans φ, ?_, fun t => ?_⟩
    · change φ (φ' 0) = 0
      rw [hφ0', hφ0]
    · change γ''.arc i t = ψ' 1 (ψ 1 (γ.arc i (φ (φ' t))))
      rw [hφ', hφ]
  · intro j
    obtain ⟨φ, hφp, hφ⟩ := hcirc j
    obtain ⟨φ', hφp', hφ'⟩ := hcirc' j
    refine ⟨φ'.trans φ, fun s => ?_, fun s => ?_⟩
    · change φ (φ' (s + 2 * Real.pi)) = φ (φ' s) + 2 * Real.pi
      rw [hφp', hφp]
    · change γ''.toFun j s = ψ' 1 (ψ 1 (γ.toFun j (φ (φ' s))))
      rw [hφ', hφ]

/-- Equivalence of links of a given pattern is an equivalence relation. -/
theorem equivalent_equivalence : Equivalence (Equivalent (I := I) (M := M) (P := P) (c := c)) :=
  ⟨Equivalent.refl, Equivalent.symm, Equivalent.trans⟩

/-- An equivalence of links is realised by a diffeomorphism of the manifold that carries the
image of the first link onto the image of the second. -/
theorem Equivalent.exists_image_carrier {γ γ' : Link I M P c} (h : γ.Equivalent γ') :
    ∃ ψ : M ≃ₘ⟮I, I⟯ M, γ'.carrier = ψ '' γ.carrier := by
  obtain ⟨ψ, -, -, -, harc, hcirc⟩ := h
  refine ⟨ψ 1, ?_⟩
  ext x
  simp only [mem_carrier, Set.mem_image]
  constructor
  · rintro (⟨i, t, rfl⟩ | ⟨j, s, rfl⟩)
    · obtain ⟨φ, -, hφ⟩ := harc i
      exact ⟨γ.arc i (φ t), Or.inl ⟨i, φ t, rfl⟩, (hφ t).symm⟩
    · obtain ⟨φ, -, hφ⟩ := hcirc j
      exact ⟨γ.toFun j (φ s), Or.inr ⟨j, φ s, rfl⟩, (hφ s).symm⟩
  · rintro ⟨y, ⟨i, t, rfl⟩ | ⟨j, s, rfl⟩, rfl⟩
    · obtain ⟨φ, -, hφ⟩ := harc i
      exact Or.inl ⟨i, φ.symm t, by rw [hφ, Diffeomorph.apply_symm_apply]⟩
    · obtain ⟨φ, -, hφ⟩ := hcirc j
      exact Or.inr ⟨j, φ.symm s, by rw [hφ, Diffeomorph.apply_symm_apply]⟩

end Link

end Clasper

noncomputable section

namespace Clasper

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The closed link without components. -/
def noCircles [IsManifold I ∞ M] [T2Space M] : Knot.Link I M 0 where
  toFun i := i.elim0
  contMDiff' i := i.elim0
  periodic' i := i.elim0
  mfderiv_ne_zero' i := i.elim0
  injective' i := i.elim0

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {X : Type*} [TopologicalSpace X] [ChartedSpace G X]

/-- The link in the product `X × [0, 1]` of a manifold without boundary and the interval whose
arcs are the graphs `t ↦ (p k t, t)` of `n` smooth motions `p k` of points of `X` that never
collide, and whose circle components are those of a closed link `L` of `X × [0, 1]` which lies at
heights strictly between `0` and `1` and does not meet the graphs.  The pattern places the end
points at `(p k 0, 0)` and `(p k 1, 1)`. -/
def ofGraphLink [BoundarylessManifold J X] {n c : ℕ} (p : Fin n → Set.Icc (0 : ℝ) 1 → X)
    (hp : ∀ k, ContMDiff (𝓡∂ 1) J ∞ (p k)) (hinj : ∀ k k' t, p k t = p k' t → k = k')
    (L : Knot.Link (J.prod (𝓡∂ 1)) (X × Set.Icc (0 : ℝ) 1) c)
    (hL : ∀ j s, 0 < ((L.toFun j s).2 : ℝ) ∧ ((L.toFun j s).2 : ℝ) < 1)
    (hpL : ∀ k j s, p k (L.toFun j s).2 ≠ (L.toFun j s).1) :
    Link (J.prod (𝓡∂ 1)) (X × Set.Icc (0 : ℝ) 1)
      (fun e : Fin n × Bool => (p e.1 (if e.2 then (1 : unitInterval) else 0),
        if e.2 then (1 : unitInterval) else 0)) c where
  toLink := L
  arc k t := (p k t, t)
  arc_zero' _ := rfl
  arc_one' _ := rfl
  arc_contMDiff' k := (hp k).prodMk contMDiff_id
  arc_mfderiv_ne_zero' k t := mfderiv_graph_ne_zero (hp k) t
  arc_injective' k k' t t' h := by
    obtain rfl : t = t' := congrArg Prod.snd h
    exact ⟨hinj k k' t (congrArg Prod.fst h), rfl⟩
  arc_ne_circle' k t j s h := by
    apply hpL k j s
    rw [← h]
  arc_mem_boundary_iff' k t := mem_boundary_thickened_iff (p k t, t)
  arc_transverse' k t ht := exists_transverse_graph (p k) t ht
  circle_mem_interior' j s := (mem_interior_thickened_iff _).2 (hL j s)

/-- The link in the product `X × [0, 1]` of a manifold without boundary and the interval whose
arcs are the graphs `t ↦ (p k t, t)` of `n` smooth motions `p k` of points of `X` that never
collide: at each height `t` the points `p k t` are pairwise distinct.  There are no circle
components, and the pattern places the end points at `(p k 0, 0)` and `(p k 1, 1)`.  Vertical
segments and geometric braids are of this form. -/
def ofGraph [IsManifold J ∞ X] [T2Space X] [BoundarylessManifold J X] {n : ℕ}
    (p : Fin n → Set.Icc (0 : ℝ) 1 → X)
    (hp : ∀ k, ContMDiff (𝓡∂ 1) J ∞ (p k)) (hinj : ∀ k k' t, p k t = p k' t → k = k') :
    Link (J.prod (𝓡∂ 1)) (X × Set.Icc (0 : ℝ) 1)
      (fun e : Fin n × Bool => (p e.1 (if e.2 then (1 : unitInterval) else 0),
        if e.2 then (1 : unitInterval) else 0)) 0 :=
  ofGraphLink p hp hinj noCircles (fun j => j.elim0) fun _ j => j.elim0

/-- A closed link in a manifold without boundary, as a link without arc components; its
pattern `P` has no end points. -/
def ofLink [BoundarylessManifold I M] {c : ℕ} {P : Fin 0 × Bool → M} (L : Knot.Link I M c) :
    Link I M P c where
  toLink := L
  arc i := i.elim0
  arc_zero' i := i.elim0
  arc_one' i := i.elim0
  arc_contMDiff' i := i.elim0
  arc_mfderiv_ne_zero' i := i.elim0
  arc_injective' i := i.elim0
  arc_ne_circle' i := i.elim0
  arc_mem_boundary_iff' i := i.elim0
  arc_transverse' i := i.elim0
  circle_mem_interior' j s := by
    rw [ModelWithCorners.interior_eq_univ]
    trivial

@[simp] theorem toLink_ofLink [BoundarylessManifold I M] {c : ℕ} {P : Fin 0 × Bool → M}
    (L : Knot.Link I M c) : (ofLink L : Link I M P c).toLink = L := rfl

/-- The image of a link without arcs is the image of its closed link. -/
theorem carrier_eq_toLink_carrier {c : ℕ} {P : Fin 0 × Bool → M} (γ : Link I M P c) :
    γ.carrier = γ.toLink.carrier := by
  ext x
  rw [mem_carrier, Knot.Link.mem_carrier]
  constructor
  · rintro (⟨i, -⟩ | h)
    · exact i.elim0
    · exact h
  · exact Or.inr

variable {a c : ℕ} {P : Fin a × Bool → M}

/-- The closed links of equivalent links are isotopic. -/
theorem Equivalent.isotopic_toLink {γ γ' : Link I M P c} (h : γ.Equivalent γ') :
    γ.toLink.IsotopicB γ'.toLink := by
  have := γ.isManifold
  have := γ.t2Space
  obtain ⟨ψ, hsm, h0, -, -, hcirc⟩ := h
  choose φ hφper hφ using hcirc
  have h1 : γ.toLink.IsotopicB (γ.toLink.mapDiffeo (ψ 1)) := by
    refine ⟨fun u => γ.toLink.mapDiffeo (ψ u), fun j => ?_, ?_, rfl⟩
    · have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) ∞
          (fun p : ℝ × ℝ => (p.1, γ.toLink j p.2)) :=
        contMDiff_fst.prodMk ((γ.toLink.contMDiff j).comp contMDiff_snd)
      exact hsm.comp h2
    · apply Knot.Link.ext
      intro j t
      change ψ 0 (γ.toLink j t) = γ.toLink j t
      rw [h0]
      rfl
  refine h1.trans (Knot.Link.isotopic_of_reparam (fun j => φ j)
    (fun j => contMDiff_iff_contDiff.1 (φ j).contMDiff)
    (fun j t => deriv_pos_of_diffeomorph_of_add_two_pi (φ j) (hφper j) t) hφper fun j t => ?_)
  exact hφ j t

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Links without arcs in a finite-dimensional real normed space whose closed links are isotopic
are equivalent: a smooth isotopy of closed links extends to a smooth ambient isotopy. -/
theorem equivalent_of_isotopic_toLink {P : Fin 0 × Bool → F} {γ γ' : Link 𝓘(ℝ, F) F P c}
    (h : γ.toLink.IsotopicB γ'.toLink) : γ.Equivalent γ' := by
  obtain ⟨L, hL, hL0, hL1⟩ := h
  obtain ⟨ψ, hψ, hψ0, hψ1, -⟩ := Knot.exists_diffeomorph_family_of_curveFamily
    (F := fun u j t => L u j t)
    (fun j => Knot.Link.contMDiff_prod_iff_contDiff.1 (hL j)) (fun u j => (L u).periodic j)
    (fun u j t => (L u).deriv_ne_zero j t) (fun u j j' s t hst => (L u).injective hst) 0 1
  refine ⟨ψ, ?_, hψ0, fun _ e => e.1.elim0, fun i => i.elim0, fun j => ?_⟩
  · have h1 : ContMDiff 𝓘(ℝ, ℝ × F) 𝓘(ℝ, F) ∞ (fun p : ℝ × F => ψ p.1 p.2) := hψ.contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h1
    exact h1
  · refine ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun s => ?_⟩
    have h2 := hψ1 j s
    rw [hL0, hL1] at h2
    exact h2.symm

/-- For links without arcs in a finite-dimensional real normed space, equivalence (ambient
isotopy) is the same as isotopy of the closed links. -/
theorem equivalent_iff_isotopic_toLink {P : Fin 0 × Bool → F} {γ γ' : Link 𝓘(ℝ, F) F P c} :
    γ.Equivalent γ' ↔ γ.toLink.IsotopicB γ'.toLink :=
  ⟨Equivalent.isotopic_toLink, equivalent_of_isotopic_toLink⟩

end NormedSpace

end Link

end Clasper
