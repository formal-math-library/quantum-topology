/-
Two-chains in punctured space modulo the cycles of degree zero.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CylinderDegree

/-!
# Two-chains of vectors modulo cycles of degree zero

The degrees of fields on spanning chains are sums of degrees on cylinders, which are cycles only
when put together.  Modulo the two-cycles of nonzero vectors of degree zero the parts can be
computed separately: a square of families of vectors relates the four cylinders on its sides, and
the cylinder of a path of vectors in a frame depends only on the ends of the path.

## Main definitions

* `Canon.FieldDegree.negligible`, `Canon.FieldDegree.DegreeClass`: the cycles of degree zero and
  the quotient by them.
* `Canon.FieldDegree.cylinderClass`: the class of a family of vectors on the cylinder over a
  one-chain.
* `Canon.FieldDegree.arcClass`: that of a path between two vectors in a frame.

## Main results

* `Canon.FieldDegree.cylinderClass_square`
* `Canon.FieldDegree.cylinderClass_concat`
* `Canon.FieldDegree.arcClass_trans`
-/

noncomputable section

open Set

namespace Canon.FieldDegree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The two-cycles of nonzero vectors which have degree zero. -/
def negligible : AddSubgroup (singularChains E3 2) where
  carrier := {c | c ∈ chainsWithin ({0}ᶜ : Set E3) 2 ∧ singularBoundary E3 1 c = 0 ∧
    sphereDegree c = 0}
  zero_mem' := ⟨zero_mem _, map_zero _, sphereDegree_zero⟩
  add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by rw [map_add, ha.2.1, hb.2.1, add_zero],
    by rw [sphereDegree_add ha.1 ha.2.1 hb.1 hb.2.1, ha.2.2, hb.2.2, add_zero]⟩
  neg_mem' := fun {a} ha => ⟨neg_mem ha.1, by rw [map_neg, ha.2.1, neg_zero],
    by rw [sphereDegree_neg ha.1 ha.2.1, ha.2.2, neg_zero]⟩

/-- Two-chains of vectors modulo the negligible cycles. -/
abbrev DegreeClass := singularChains E3 2 ⧸ negligible

/-- The class of a two-chain of vectors. -/
abbrev degreeClass (c : singularChains E3 2) : DegreeClass := QuotientAddGroup.mk c

/-- The boundary of a three-chain of nonzero vectors is negligible. -/
theorem degreeClass_boundary {c : singularChains E3 3}
    (hc : c ∈ chainsWithin ({0}ᶜ : Set E3) 3) :
    degreeClass (singularBoundary E3 2 c) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 ⟨singularBoundary_mem_chainsWithin hc,
    singularBoundary_boundary c, sphereDegree_boundary hc⟩

/-- Two cycles of nonzero vectors of one class have one degree. -/
theorem sphereDegree_eq_of_degreeClass_eq {c c' : singularChains E3 2}
    (hc : c ∈ chainsWithin ({0}ᶜ : Set E3) 2) (hc0 : singularBoundary E3 1 c = 0)
    (h : degreeClass c = degreeClass c') : sphereDegree c = sphereDegree c' := by
  obtain ⟨n, hn, rfl⟩ : ∃ n ∈ negligible, c + n = c' :=
    ⟨-c + c', QuotientAddGroup.eq.1 h, add_neg_cancel_left c c'⟩
  rw [sphereDegree_add hc hc0 hn.1 hn.2.1, hn.2.2, add_zero]

/-- The classes of two cycles of nonzero vectors of one degree are equal. -/
theorem degreeClass_eq_of_sphereDegree_eq {c c' : singularChains E3 2}
    (hc : c ∈ chainsWithin ({0}ᶜ : Set E3) 2) (hc0 : singularBoundary E3 1 c = 0)
    (hc' : c' ∈ chainsWithin ({0}ᶜ : Set E3) 2) (hc'0 : singularBoundary E3 1 c' = 0)
    (h : sphereDegree c = sphereDegree c') : degreeClass c = degreeClass c' := by
  refine QuotientAddGroup.eq.2 ⟨add_mem (neg_mem hc) hc', ?_, ?_⟩
  · rw [map_add, map_neg, hc0, hc'0, neg_zero, add_zero]
  · rw [sphereDegree_add (neg_mem hc) (by rw [map_neg, hc0, neg_zero]) hc' hc'0,
      sphereDegree_neg hc hc0, h, neg_add_cancel]

/-- The negation of vectors, on classes. -/
def negClass : DegreeClass →+ DegreeClass :=
  QuotientAddGroup.map negligible negligible (pushChain antipode 2) fun c hc =>
    ⟨pushChain_mem_chainsWithin antipode (fun v hv => neg_ne_zero.2 hv) hc.1,
      by rw [← pushChain_singularBoundary, hc.2.1, map_zero],
      by rw [sphereDegree_antipode hc.1 hc.2.1, hc.2.2, neg_zero]⟩

theorem negClass_degreeClass (c : singularChains E3 2) :
    negClass (degreeClass c) = degreeClass (pushChain antipode 2 c) := rfl

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class of a family of vectors on the cylinder over a one-chain. -/
def cylinderClass (G : C(X × ℝ, E3)) : singularChains X 1 →+ DegreeClass :=
  (QuotientAddGroup.mk' negligible).comp ((pushChain G 2).comp (prismChain X 1 1))

theorem cylinderClass_apply (G : C(X × ℝ, E3)) (z : singularChains X 1) :
    cylinderClass G z = degreeClass (pushChain G 2 (prismChain X 1 1 z)) := rfl

/-- Families that agree up to time one over the chain have one class. -/
theorem cylinderClass_congr {G G' : C(X × ℝ, E3)} {A : Set X} {z : singularChains X 1}
    (hz : z ∈ chainsWithin A 1) (h : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, G (x, t) = G' (x, t)) :
    cylinderClass G z = cylinderClass G' z :=
  congrArg degreeClass
    (pushChain_congr (fun p hp => h p.1 hp.1 p.2 hp.2) (prismChain_one_mem_chainsWithin hz))

/-- Families that agree up to time one have one class. -/
theorem cylinderClass_congr_univ {G G' : C(X × ℝ, E3)} {z : singularChains X 1}
    (h : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, G (x, t) = G' (x, t)) :
    cylinderClass G z = cylinderClass G' z :=
  cylinderClass_congr (A := univ) (by rw [chainsWithin_univ]; exact AddSubgroup.mem_top _)
    fun x _ => h x

/-- The class over the image of a chain is that of the family composed with the map. -/
theorem cylinderClass_pushChain (G : C(X × ℝ, E3)) (f : C(Y, X)) (y : singularChains Y 1) :
    cylinderClass G (pushChain f 1 y) =
      cylinderClass (G.comp (f.prodMap (ContinuousMap.id ℝ))) y := by
  rw [cylinderClass_apply, cylinderClass_apply, ← pushChain_prismChain, ← pushChain_comp]

/-- The negated family has the negated class. -/
theorem negClass_cylinderClass (G : C(X × ℝ, E3)) (z : singularChains X 1) :
    negClass (cylinderClass G z) = cylinderClass (antipode.comp G) z := by
  rw [cylinderClass_apply, cylinderClass_apply, negClass_degreeClass, ← pushChain_comp]

/-- The classes of the two ends of a family on a chain differ by the class on the cylinder over
the boundary. -/
theorem degreeClass_sub_eq_cylinderClass {G : C(X × ℝ, E3)} (hne : ∀ p, G p ≠ 0)
    (S : singularChains X 2) :
    degreeClass (pushChain (timeSlice G 1) 2 S) - degreeClass (pushChain (timeSlice G 0) 2 S) =
      cylinderClass G (singularBoundary X 1 S) := by
  have h := degreeClass_boundary (pushChain_mem_punctured hne (prismChain X 1 2 S))
  rw [singularBoundary_pushChain_prismChain] at h
  simp only [degreeClass, QuotientAddGroup.mk_sub] at h
  exact sub_eq_zero.1 h

/-- The bottom side of a square of families. -/
def sideBottom (H : C((X × ℝ) × ℝ, E3)) : C(X × ℝ, E3) :=
  ⟨fun p => H (p, 0), by fun_prop⟩

/-- The top side of a square of families. -/
def sideTop (H : C((X × ℝ) × ℝ, E3)) : C(X × ℝ, E3) :=
  ⟨fun p => H (p, 1), by fun_prop⟩

/-- The left side of a square of families. -/
def sideLeft (H : C((X × ℝ) × ℝ, E3)) : C(X × ℝ, E3) :=
  ⟨fun p => H ((p.1, 0), p.2), by fun_prop⟩

/-- The right side of a square of families. -/
def sideRight (H : C((X × ℝ) × ℝ, E3)) : C(X × ℝ, E3) :=
  ⟨fun p => H ((p.1, 1), p.2), by fun_prop⟩

/-- **The square lemma.**  Over a cycle the classes of the four sides of a square of families of
nonzero vectors add up to zero. -/
theorem cylinderClass_square {H : C((X × ℝ) × ℝ, E3)} (hne : ∀ p, H p ≠ 0)
    {z : singularChains X 1} (hz : singularBoundary X 0 z = 0) :
    cylinderClass (sideTop H) z - cylinderClass (sideBottom H) z =
      cylinderClass (sideRight H) z - cylinderClass (sideLeft H) z := by
  have h := degreeClass_sub_eq_cylinderClass hne (prismChain X 1 1 z)
  rw [singularBoundary_prismChain, hz, map_zero, sub_zero, map_sub, cylinderClass_pushChain,
    cylinderClass_pushChain] at h
  exact h

section Frame

variable (T : C(X × E3, E3))

/-- A frame is a family of maps of vectors that keeps them from zero and commutes with
negation. -/
structure IsFrame : Prop where
  ne_zero : ∀ x v, v ≠ 0 → T (x, v) ≠ 0
  map_neg : ∀ x v, T (x, -v) = -T (x, v)

/-- A path of vectors read in a frame. -/
def frameFamily (γ : C(ℝ, E3)) : C(X × ℝ, E3) :=
  ⟨fun p => T (p.1, γ p.2), by fun_prop⟩

variable {T}

/-- A path with one value gives the class zero over cycles. -/
theorem cylinderClass_const (hT : IsFrame T) {v : E3} (hv : v ≠ 0) {G : C(X × ℝ, E3)}
    (hG : ∀ x t, G (x, t) = T (x, v)) {z : singularChains X 1}
    (hz : singularBoundary X 0 z = 0) : cylinderClass G z = 0 := by
  have hne : ∀ p, G p ≠ 0 := fun p => by rw [hG p.1 p.2]; exact hT.ne_zero _ _ hv
  refine (QuotientAddGroup.eq_zero_iff _).2 ⟨pushChain_mem_punctured hne _,
    singularBoundary_cylinder (K := univ) (fun x _ => by rw [hG, hG])
      (by rw [chainsWithin_univ]; exact AddSubgroup.mem_top _) hz,
    cylinderDegree_eq_zero_of_loop T hT.ne_zero hT.map_neg (ContinuousMap.const _ v)
      (fun _ => hv) rfl hG hz⟩

/-- A path in the punctured space, extended to all times. -/
private def extendPath {a b : {v : E3 // v ≠ 0}} (p : Path a b) : C(ℝ, E3) :=
  ⟨fun t => p.extend t, by fun_prop⟩

/-- The class of a path from `a` to `b` in the frame, which is that of any other. -/
def arcClass (T : C(X × E3, E3)) (a b : E3) (z : singularChains X 1) : DegreeClass :=
  if h : a ≠ 0 ∧ b ≠ 0 then
    haveI := simplyConnectedSpace_punctured
    cylinderClass (frameFamily T
      (extendPath (PathConnectedSpace.somePath (⟨a, h.1⟩ : {v : E3 // v ≠ 0}) ⟨b, h.2⟩))) z
  else 0

/-- **The class of a path in a frame depends only on its ends.** -/
theorem cylinderClass_eq_arcClass (hT : IsFrame T) {G : C(X × ℝ, E3)} (γ : C(ℝ, E3))
    (hG : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, G (x, t) = T (x, γ t))
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) {a b : E3} (ha : γ 0 = a) (hb : γ 1 = b)
    {z : singularChains X 1} (hz : singularBoundary X 0 z = 0) :
    cylinderClass G z = arcClass T a b z := by
  have := simplyConnectedSpace_punctured
  have ha0 : a ≠ 0 := ha ▸ hγ 0 ⟨le_rfl, zero_le_one⟩
  have hb0 : b ≠ 0 := hb ▸ hγ 1 ⟨zero_le_one, le_rfl⟩
  let A : {v : E3 // v ≠ 0} := ⟨a, ha0⟩
  let B : {v : E3 // v ≠ 0} := ⟨b, hb0⟩
  let p : Path A B :=
    { toFun := fun t => ⟨γ t, hγ t t.2⟩
      continuous_toFun := (γ.continuous.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext ha
      target' := Subtype.ext hb }
  let q : Path A B := PathConnectedSpace.somePath A B
  obtain ⟨F⟩ : Path.Homotopic p q := SimplyConnectedSpace.paths_homotopic _ _
  let H : C((X × ℝ) × ℝ, E3) :=
    ⟨fun r => T (r.1.1, (F (projIcc 0 1 zero_le_one r.2, projIcc 0 1 zero_le_one r.1.2)).1), by
      fun_prop⟩
  have hH : ∀ r, H r ≠ 0 := fun r => hT.ne_zero _ _ (F _).2
  have h := cylinderClass_square hH hz
  rw [cylinderClass_const hT (G := sideRight H) hb0 (fun x t => by simp [H, sideRight, B]) hz,
    cylinderClass_const hT (G := sideLeft H) ha0 (fun x t => by simp [H, sideLeft, A]) hz,
    sub_zero, sub_eq_zero] at h
  rw [arcClass, dif_pos ⟨ha0, hb0⟩]
  refine Eq.trans ?_ (h.symm.trans (cylinderClass_congr_univ fun x t ht => ?_))
  · exact cylinderClass_congr_univ fun x t ht => by
      simp [H, sideBottom, p, hG x t ht, projIcc_of_mem _ ht]
  · simp [H, sideTop, q, frameFamily, extendPath, Path.extend, IccExtend, A, B]

/-- The two halves of a family concatenate. -/
theorem cylinderClass_concat (hT : IsFrame T) {L G G' : C(X × ℝ, E3)} (hne : ∀ p, L p ≠ 0)
    {b : E3} (hb : b ≠ 0) (hL : ∀ x, L (x, 1) = T (x, b))
    (hG : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, G (x, t) = L (x, t / 2))
    (hG' : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, G' (x, t) = L (x, (1 + t) / 2))
    {z : singularChains X 1} (hz : singularBoundary X 0 z = 0) :
    cylinderClass L z = cylinderClass G z + cylinderClass G' z := by
  let H : C((X × ℝ) × ℝ, E3) :=
    ⟨fun r => L (r.1.1, r.1.2 + r.2 * (1 - r.1.2) / 2), by fun_prop⟩
  have h := cylinderClass_square (H := H) (fun r => hne _) hz
  rw [cylinderClass_congr_univ (G := sideTop H) (G' := G') fun x t ht => by
        rw [hG' x t ht]; exact congrArg L (Prod.ext rfl (show t + 1 * (1 - t) / 2 = _ by ring)),
    cylinderClass_congr_univ (G := sideBottom H) (G' := L) fun x t ht =>
      congrArg L (Prod.ext rfl (show t + 0 * (1 - t) / 2 = t by ring)),
    cylinderClass_congr_univ (G := sideLeft H) (G' := G) fun x t ht => by
        rw [hG x t ht]; exact congrArg L (Prod.ext rfl (show 0 + t * (1 - 0) / 2 = _ by ring)),
    cylinderClass_const hT (G := sideRight H) hb (fun x t => by
        rw [← hL x]; exact congrArg L (Prod.ext rfl (show 1 + t * (1 - 1) / 2 = 1 by ring))) hz,
    zero_sub] at h
  linear_combination (norm := abel) -h

/-- **Paths in a frame compose.** -/
theorem arcClass_trans (hT : IsFrame T) {a b c : E3} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {z : singularChains X 1} (hz : singularBoundary X 0 z = 0) :
    arcClass T a b z + arcClass T b c z = arcClass T a c z := by
  have := simplyConnectedSpace_punctured
  let A : {v : E3 // v ≠ 0} := ⟨a, ha⟩
  let B : {v : E3 // v ≠ 0} := ⟨b, hb⟩
  let C : {v : E3 // v ≠ 0} := ⟨c, hc⟩
  let p : Path A B := PathConnectedSpace.somePath A B
  let q : Path B C := PathConnectedSpace.somePath B C
  let γ := extendPath (p.trans q)
  have hγ : ∀ t, γ t ≠ 0 := fun t => ((p.trans q).extend t).2
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, γ (t / 2) = extendPath p t := fun t ht => by
    have hu : t / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    show ((p.trans q).extend (t / 2)).1 = (p.extend t).1
    rw [Path.extend_apply _ hu, Path.extend_apply _ ht, Path.trans_apply,
      dif_pos (show ((⟨t / 2, hu⟩ : unitInterval) : ℝ) ≤ 1 / 2 by simp; linarith [ht.2])]
    exact congrArg (fun s => (p s).1) (Subtype.ext (show 2 * (t / 2) = t by ring))
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, γ ((1 + t) / 2) = extendPath q t := fun t ht => by
    have hu : (1 + t) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    show ((p.trans q).extend ((1 + t) / 2)).1 = (q.extend t).1
    rw [Path.extend_apply _ hu, Path.extend_apply _ ht, Path.trans_apply]
    split_ifs with h
    · have h0 : t = 0 := by simp at h; linarith [ht.1]
      subst h0
      rw [show (⟨0, ht⟩ : unitInterval) = 0 from rfl, q.source,
        show (⟨2 * ((1 + 0) / 2), _⟩ : unitInterval) = 1 from
          Subtype.ext (show (2 : ℝ) * ((1 + 0) / 2) = 1 by ring), p.target]
    · exact congrArg (fun s => (q s).1)
        (Subtype.ext (show 2 * ((1 + t) / 2) - 1 = t by ring))
  have hL := cylinderClass_eq_arcClass hT (G := frameFamily T γ) γ (fun _ _ _ => rfl)
    (fun t _ => hγ t) (a := a) (b := c) (by simp [γ, extendPath, A])
    (by simp [γ, extendPath, C]) hz
  rw [← hL, cylinderClass_concat hT (L := frameFamily T γ) (G := frameFamily T (extendPath p))
    (G' := frameFamily T (extendPath q)) (fun x => hT.ne_zero _ _ (hγ _)) hc
    (fun x => by simp [frameFamily, γ, extendPath, C])
    (fun x t ht => congrArg (fun v => T (x, v)) (h1 t ht).symm)
    (fun x t ht => congrArg (fun v => T (x, v)) (h2 t ht).symm) hz,
    arcClass, dif_pos ⟨ha, hb⟩, arcClass, dif_pos ⟨hb, hc⟩]

/-- A path with equal ends gives the class zero. -/
theorem arcClass_self (hT : IsFrame T) {a : E3} (ha : a ≠ 0) {z : singularChains X 1}
    (hz : singularBoundary X 0 z = 0) : arcClass T a a z = 0 := by
  have h := arcClass_trans hT ha ha ha hz
  rwa [add_eq_left] at h

/-- The reversed path gives the negative class. -/
theorem arcClass_symm (hT : IsFrame T) {a b : E3} (ha : a ≠ 0) (hb : b ≠ 0)
    {z : singularChains X 1} (hz : singularBoundary X 0 z = 0) :
    arcClass T b a z = -arcClass T a b z :=
  eq_neg_of_add_eq_zero_left ((arcClass_trans hT hb ha hb hz).trans (arcClass_self hT hb hz))

/-- The negated path runs between the negated ends. -/
theorem negClass_arcClass (hT : IsFrame T) {a b : E3} (ha : a ≠ 0) (hb : b ≠ 0)
    {z : singularChains X 1} (hz : singularBoundary X 0 z = 0) :
    negClass (arcClass T a b z) = arcClass T (-a) (-b) z := by
  have := simplyConnectedSpace_punctured
  let γ := extendPath (PathConnectedSpace.somePath (⟨a, ha⟩ : {v : E3 // v ≠ 0}) ⟨b, hb⟩)
  rw [arcClass, dif_pos ⟨ha, hb⟩, negClass_cylinderClass]
  exact cylinderClass_eq_arcClass hT ⟨fun t => -γ t, by fun_prop⟩
    (fun x t _ => (hT.map_neg x _).symm)
    (fun t _ => neg_ne_zero.2 (((PathConnectedSpace.somePath
      (⟨a, ha⟩ : {v : E3 // v ≠ 0}) ⟨b, hb⟩).extend t).2)) (by simp [γ, extendPath])
    (by simp [γ, extendPath]) hz

end Frame

end Canon.FieldDegree
