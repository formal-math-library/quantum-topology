import Canon.BlobComplex.Fields
import Canon.BlobComplex.Manifold.Sanity
import Canon.Lemmas.BlobComplex.CircleCut
import Canon.Lemmas.BlobComplex.PointModel
import Canon.Lemmas.BlobComplex.TwoArcs
import Canon.Lemmas.ChainFactorization.Blob.MapModel
import Canon.Lemmas.QuantisationTheory.BlobFields.Naturality
import Canon.Lemmas.QuantisationTheory.BlobPoints.Surface
import Canon.Lemmas.QuantisationTheory.BlobRestrict.Points
import Canon.Models.ChainFactorization.BlobGluing.Torus
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Tests for systems of fields

* Maps to a space form a system of fields: gluing is the factorisation through the glued
  manifold, a product field the composite with the projection.
* Finitely many labelled points in curves, the pictures of an algebra, form a system of fields.  A
  configuration with a point on a cut does not split there, one without does, and after an
  isotopy each splits.
* Labelled points in surfaces form a two-dimensional system of fields: on the torus cut along a
  circle and on the cylinder cut along an arc, with corners, a point on the cut prevents splitting,
  and an isotopy cures it.  Maps split along every cut.
* On the circle every field of every system splits at a given point up to extended isotopy.
* Fields on two pieces glue only if they agree on the seam.
* The empty assignment is no system of fields: above the dimension there are none, below there
  is one on an empty manifold.
* Two product arcs closed at both ends give the product field of one arc closed up; the product
  field of a point remembers the field on the point.
* Extended isotopy can make an injective map non-injective, which no homeomorphism does; it keeps
  the image of a map, so one boundary value does not make fields extended isotopic, and neither
  does a homeomorphism that merely fixes the boundary.
* Fields that close up agree at the two ends, finitely many split after one homeomorphism, and
  every collaring homeomorphism acts on every map.
* Shrinking the collar attached to an end of the interval is a collar map; in any collar map the
  end `0` of the collar is attached along the included part of the boundary, and along the empty
  part it is the identity.
* Collaring homeomorphisms keep functions that are constant along the fibres of the bicollar.
* The collar map at the end of the interval compresses a map to the first half and holds its end
  value on the second; a collar map keeps the image of a map.
* A manifold with nothing added has the same fields, gluing along nothing changes nothing, and a
  product field splits at the middle only into two product fields.
* Restricting to a piece asks for no cut inside the rest of the manifold, so a point at the cut
  of the circle restricts to the empty piece, though to no field on the interval closed up there.
* An isotopy relative to the boundary keeps boundary values; a product field does not see the
  direction of the interval.
* Linearised, the fields on a disjoint union with a boundary condition are the tensor product.
-/

noncomputable section

namespace BlobComplex.FieldsSanity

open MapModel

open Classical

variable (n : ℕ) (T : Type) [TopologicalSpace T]

/-- For two values, a gluing along a non-empty seam rejects some pair of values on the two
copies: fields glue only if they agree. -/
theorem glue_maps_eq_none {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W)
    (f : (maps n T).Field X) (p : g.seam) (h : f.1 (g.fst p).1 ≠ f.1 (g.snd p).1) :
    (maps n T).glue g f = none := by
  by_contra hne
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hne
  exact h ((exists_glueMaps_iff g f).1 ⟨w, hw⟩ p)

/-- The boundary restriction of a map is its restriction. -/
theorem maps_bd {k : ℕ} {X : Manifold (k + 1)} (f : (maps n T).Field X) (x : X.boundary) :
    ((maps n T).bd f).1 x = f.1 x.1 :=
  rfl

/-- No system of fields has no fields at all: there is one on the empty manifold. -/
theorem exists_field (S : SystemOfFields n) (X : Manifold 0) [IsEmpty X] :
    Nonempty (S.Field X) :=
  (S.nonempty_unique_field X (Nat.zero_le n) ‹_›).map fun u => u.default

/-- The end `0` of the collar lies on the included part of the boundary. -/
theorem collaringHomeo_seam {k : ℕ} {M : Manifold (k + 1)} (C : CollaringHomeo M) (p : C.base) :
    C.attach.proj (Sum.inl (C.incl p).1) = C.attach.proj (Sum.inr (p, 0)) :=
  (C.attach.proj_eq_iff _ _).2
    (Or.inr ⟨C.seamEquiv p, Or.inl ⟨(C.attach_fst p).symm, (C.attach_snd p).symm⟩⟩)

/-- There are systems of fields in every dimension. -/
theorem nonempty_systemOfFields (n : ℕ) : Nonempty (SystemOfFields n) :=
  ⟨maps n Unit⟩

/-- Above the dimension there are no fields. -/
theorem no_field_above (S : SystemOfFields n) {k : ℕ} (X : Manifold k) (hk : n < k) :
    IsEmpty (S.Field X) :=
  S.isEmpty_field X hk

/-- Gluing in two steps gives the field glued in one step. -/
theorem glue_glue (S : SystemOfFields n) {k : ℕ} {X Z W : Manifold (k + 1)} (g₁ : Gluing X Z)
    (g₂ : Gluing Z W) (g : Gluing X W) (hg : ∀ p, g.proj p = g₂.proj (g₁.proj p))
    (x : S.Field X) (z : S.Field Z) (w w' : S.Field W) (h₁ : S.glue g₁ x = some z)
    (h₂ : S.glue g₂ z = some w) (h : S.glue g x = some w') : w = w' := by
  refine S.glue_assoc (.glue g₁ (.glue g₂ (.homeo (Homeomorph.refl _))))
    (.glue g (.homeo (Homeomorph.refl _))) (ContinuousMap.ext fun p => (hg p).symm) x w w' ?_ ?_
  · exact Option.bind_eq_some_iff.2
      ⟨z, h₁, Option.bind_eq_some_iff.2 ⟨w, h₂, congrArg some (S.map_refl _ w)⟩⟩
  · exact Option.bind_eq_some_iff.2 ⟨w', h, congrArg some (S.map_refl _ w')⟩

open Topology ManifoldSanity in
/-- The product field of a point remembers the field on the point. -/
theorem prod_point_injective (S : SystemOfFields n) (hn : 0 < n) (c c' : S.Field point)
    (h : S.prod point hn c = S.prod point hn c') : c = c' := by
  have hb : ∀ t : unitInterval, ((PUnit.unit, t) : point.prodInterval) ∈
      TopManifold.boundary 1 point.prodInterval ↔ t = 0 ∨ t = 1 := fun t => by
    refine (TopManifold.mem_boundary_iff_of_isOpenEmbedding
      (Homeomorph.punitProd unitInterval).symm.isOpenEmbedding t).trans ?_
    rw [TopManifold.boundary_unitInterval]
    simp
  let i : C(point, point.prodInterval.boundary) :=
    ⟨fun _ => ⟨(PUnit.unit, 0), (hb 0).2 (Or.inl rfl)⟩, continuous_const⟩
  let j : C(point, point.prodInterval.boundary) :=
    ⟨fun _ => ⟨(PUnit.unit, 1), (hb 1).2 (Or.inr rfl)⟩, continuous_const⟩
  let e : point.sum point ≃ₜ point.prodInterval.boundary :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (Sum.elim i j) ⟨by
        rintro (u | u) (v | v) huv
        · rfl
        · exact absurd (congrArg (fun q : point.prodInterval.boundary => q.1.2) huv) zero_ne_one
        · exact absurd (congrArg (fun q : point.prodInterval.boundary => q.1.2) huv) one_ne_zero
        · rfl, by
        rintro ⟨⟨u, t⟩, ht⟩
        rcases (hb t).1 ht with rfl | rfl
        exacts [⟨Sum.inl u, rfl⟩, ⟨Sum.inr u, rfl⟩]⟩)
      (continuous_sumElim.2 ⟨i.continuous, j.continuous⟩)
  obtain ⟨r, hr⟩ := S.bd_prod_end point hn c i 0 (Or.inl rfl) (fun _ => rfl) point (.homeo e)
    (fun _ => rfl) (e.injective.comp Sum.inr_injective)
  obtain ⟨r', hr'⟩ := S.bd_prod_end point hn c' i 0 (Or.inl rfl) (fun _ => rfl) point (.homeo e)
    (fun _ => rfl) (e.injective.comp Sum.inr_injective)
  rw [h, ← hr'] at hr
  exact (Prod.ext_iff.1 ((S.sumEquiv _ _).injective ((S.map e).injective (Option.some.inj hr)))).1

/-- Along the empty part of the boundary a collar map is the identity. -/
theorem collaringHomeo_isEmpty_base {k : ℕ} {M : Manifold (k + 1)} (C : CollaringHomeo M)
    (hC : IsEmpty C.base) (m : M) : C.homeo (C.attach.proj (Sum.inl m)) = m :=
  C.homeo_outside m fun ⟨q, _⟩ => isEmptyElim q.1

/-- A function constant along the fibres of the bicollar is unchanged by the collaring
homeomorphism: the collar is only compressed, not moved sideways. -/
theorem collaringHomeo_fibre_invariant : ∀ {k : ℕ} {M : Manifold (k + 1)} (C : CollaringHomeo M)
    (f : C.total → ℝ), (∀ p s s', f (C.collar (p, s)) = f (C.collar (p, s'))) →
      ∀ u, f (C.attach.proj (Sum.inl (C.homeo u))) = f u := by
  intro k M C f hf u
  by_cases hu : ∃ q : C.base × Set.Icc (-1 : ℝ) 1, -1 < (q.2 : ℝ) ∧ C.collar q = u
  · obtain ⟨⟨p, t⟩, -, rfl⟩ := hu
    obtain ⟨s, -, hs⟩ := C.homeo_fibre p t
    exact (congrArg f hs).trans (hf p s t)
  · obtain ⟨m | ⟨p, t⟩, rfl⟩ := C.attach.proj_surjective u
    · exact congrArg (fun m => f (C.attach.proj (Sum.inl m)))
        (C.homeo_outside m fun ⟨q, hq, he⟩ => hu ⟨q, hq, he⟩)
    · exact (hu ⟨(p, ⟨t, by linarith [t.2.1], t.2.2⟩), by
        show (-1 : ℝ) < t; linarith [t.2.1], C.collar_of_nonneg p t _ rfl⟩).elim

section Collar

open Set Topology ManifoldSanity

/-- Shrinking the collar attached to an end of the interval is a collar map. -/
def shrink : CollaringHomeo interval where
  base := point
  incl := endPoint 1 (Or.inr rfl)
  incl_injective := Function.injective_of_subsingleton (α := PUnit) _
  total := doubled
  attach := attachEnd
  seamEquiv := Homeomorph.refl _
  attach_fst _ := rfl
  attach_snd _ := rfl
  collar := ⟨fun q : PUnit × Icc (-1 : ℝ) 1 =>
    (⟨1 + q.2, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩ : Icc (0 : ℝ) 2), by fun_prop⟩
  collar_injective u v h := Prod.ext rfl (Subtype.ext (add_left_cancel (congrArg Subtype.val h)))
  isOpen_collar := by
    refine Eq.mpr (congrArg IsOpen ?_)
      ((isOpen_Ioi (a := (0 : ℝ))).preimage
        (continuous_subtype_val : Continuous (Subtype.val : Icc (0 : ℝ) 2 → ℝ)))
    ext (x : Icc (0 : ℝ) 2)
    constructor
    · rintro ⟨q, hq, rfl⟩
      show (0 : ℝ) < 1 + q.2
      linarith [show (-1 : ℝ) < q.2 from hq]
    · intro (hx : (0 : ℝ) < x.1)
      refine ⟨(PUnit.unit, ⟨x.1 - 1, by linarith, by linarith [x.2.2]⟩), ?_, Subtype.ext ?_⟩
      · show (-1 : ℝ) < x.1 - 1; linarith
      · show 1 + (x.1 - 1) = x.1; ring
  collar_of_nonneg _ t s h := Subtype.ext (by show 1 + (s : ℝ) = 1 + (t : ℝ); rw [h])
  collar_of_nonpos _ s h :=
    ⟨(⟨1 + s, by linarith [s.2.1], by linarith⟩ : unitInterval), rfl⟩
  homeo := iccHomeoI (0 : ℝ) 2 two_pos
  homeo_outside (m : unitInterval) h := by
    rcases m.2.1.lt_or_eq with h' | h'
    · refine absurd ⟨(PUnit.unit, ⟨(m : ℝ) - 1, by linarith, by linarith [m.2.2]⟩), ?_, Subtype.ext ?_⟩ h
      · show (-1 : ℝ) < (m : ℝ) - 1; linarith
      · show 1 + ((m : ℝ) - 1) = m; ring
    · refine Subtype.ext ?_
      show ((m : ℝ) - 0) / (2 - 0) = m
      rw [← h']; norm_num
  homeo_fibre _ t := ⟨⟨((1 + (t : ℝ)) - 0) / (2 - 0) - 1, by
      constructor <;> linarith [t.2.1, t.2.2]⟩, by
      show ((1 + (t : ℝ)) - 0) / (2 - 0) - 1 ≤ 0
      linarith [t.2.2], Subtype.ext (by
      show ((1 + (t : ℝ)) - 0) / (2 - 0) = 1 + (((1 + (t : ℝ)) - 0) / (2 - 0) - 1)
      ring)⟩

/-- The shrunk collar is half of the interval. -/
theorem shrink_homeo (t : unitInterval) :
    (show unitInterval from shrink.homeo (shrink.attach.proj (Sum.inr (PUnit.unit, t)))) =
      (1 + (t : ℝ)) / 2 := by
  show ((1 + (t : ℝ)) - 0) / (2 - 0) = _
  ring

end Collar

/-! ### Consequences of the laws -/

/-- A manifold with nothing added has the same fields. -/
theorem map_sumEmpty (S : SystemOfFields n) {k : ℕ} (X : Manifold k) (E : Manifold k) [IsEmpty E]
    (x : S.Field X) (p : S.Field E) :
    S.map (Homeomorph.sumEmpty X E : X.sum E ≃ₜ X) (S.sumEquiv X E (x, p)) = x := by
  have hk : k ≤ n := not_lt.1 fun hk => (S.isEmpty_field X hk).false x
  obtain ⟨uE⟩ := S.nonempty_unique_field E hk ‹_›
  have hEE : IsEmpty (E.sum E) := inferInstanceAs (IsEmpty (E ⊕ E))
  obtain ⟨uEE⟩ := S.nonempty_unique_field (E.sum E) hk hEE
  let s : X.sum E ≃ₜ X := Homeomorph.sumEmpty X E
  let t : E.sum E ≃ₜ E := Homeomorph.sumEmpty E E
  let φ : S.Field X → S.Field X := fun z => S.map s (S.sumEquiv X E (z, p))
  have hφ : ∀ z, φ (φ z) = φ z := fun z => by
    let L₁ : (X.sum E).sum E ≃ₜ X.sum E := s.sumCongr (Homeomorph.refl E)
    let L : (X.sum E).sum E ≃ₜ X := L₁.trans s
    let A : (X.sum E).sum E ≃ₜ X.sum (E.sum E) := Homeomorph.sumAssoc X E E
    let R : X.sum (E.sum E) ≃ₜ X.sum E := (Homeomorph.refl X).sumCongr t
    have hL : L = A.trans (R.trans s) := Homeomorph.ext fun u => by
      rcases u with (u | u) | u
      exacts [rfl, isEmptyElim u, isEmptyElim u]
    have h1 : S.map L (S.sumEquiv _ _ (S.sumEquiv X E (z, p), p)) = φ (φ z) := by
      show S.map (L₁.trans s) _ = _
      rw [S.map_trans, S.map_sumEquiv, S.map_refl]
    have h2 : S.map L (S.sumEquiv _ _ (S.sumEquiv X E (z, p), p)) = φ z := by
      rw [hL, S.map_trans, S.map_trans, S.map_sumAssoc, S.map_sumEquiv, S.map_refl,
        show S.map t (S.sumEquiv E E (p, p)) = p from (uE.uniq _).trans (uE.uniq p).symm]
    exact h1.symm.trans h2
  have hinj : Function.Injective φ := fun u v h =>
    (Prod.ext_iff.1 ((S.sumEquiv X E).injective ((S.map s).injective h))).1
  exact hinj (hφ x)

/-- Gluing along nothing changes nothing. -/
theorem glue_of_isEmpty_seam (S : SystemOfFields n) {k : ℕ} {X W : Manifold (k + 1)}
    (g : Gluing X W) [IsEmpty g.seam] (e : X ≃ₜ W) (he : ∀ p, e p = g.proj p) (x : S.Field X) :
    S.glue g x = some (S.map e x) := by
  have hk : k + 1 ≤ n := not_lt.1 fun hk => (S.isEmpty_field X hk).false x
  have hE : IsEmpty (g.seam.sum g.seam) := inferInstanceAs (IsEmpty (g.seam ⊕ g.seam))
  obtain ⟨u₁⟩ := S.nonempty_unique_field g.seam ((Nat.le_succ k).trans hk) ‹_›
  obtain ⟨u₂⟩ := S.nonempty_unique_field (g.seam.sum g.seam) ((Nat.le_succ k).trans hk) hE
  let h₀ : (g.seam.sum g.seam).sum X.boundary ≃ₜ X.boundary :=
    (Homeomorph.sumComm (g.seam.sum g.seam) X.boundary).trans
      (Homeomorph.sumEmpty X.boundary (g.seam.sum g.seam))
  obtain ⟨⟨q, r⟩, hr⟩ := (S.sumEquiv (g.seam.sum g.seam) X.boundary).surjective
    ((S.map h₀).symm (S.bd x))
  have hsome : (S.glue g x).isSome := by
    refine S.isSome_glue g X.boundary (.homeo h₀) (fun p => isEmptyElim p) x u₁.default r
      (congrArg some ?_)
    rw [(u₂.uniq (S.sumEquiv _ _ (u₁.default, u₁.default))).trans (u₂.uniq q).symm, hr]
    exact Equiv.apply_symm_apply _ _
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hsome
  rw [hw]
  refine congrArg some (S.glue_assoc (.glue g (.homeo (Homeomorph.refl W))) (.homeo e)
    (ContinuousMap.ext fun p => (he p).symm) x w _ ?_ rfl)
  exact Option.bind_eq_some_iff.2 ⟨w, hw, congrArg some (S.map_refl W w)⟩

/-- A product field splits at the middle, and only into two product fields. -/
theorem prod_point_halves (S : SystemOfFields n) (hn : 0 < n)
    (c : S.Field ManifoldSanity.point) (a b : S.Field ManifoldSanity.point.prodInterval) :
    S.glue ManifoldSanity.halves (S.sumEquiv _ _ (a, b)) = some (S.prod _ hn c) ↔
      a = S.prod _ hn c ∧ b = S.prod _ hn c := by
  have hc : S.glue ManifoldSanity.halves (S.sumEquiv _ _ (S.prod _ hn c, S.prod _ hn c)) =
      some (S.prod _ hn c) := by
    refine S.glue_prod_interval _ hn _ (fun y t => ⟨rfl, ?_, rfl, ?_⟩) c
    · show ((if false = true then (1 : ℝ) else 0) + t) / 2 = t / 2
      simp
    · show ((if true = true then (1 : ℝ) else 0) + t) / 2 = (1 + t) / 2
      simp
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; exact hc⟩
  exact Prod.ext_iff.1 ((S.sumEquiv _ _).injective (S.glue_injective ManifoldSanity.halves _ _
    (Option.isSome_iff_exists.2 ⟨_, h⟩) (h.trans hc.symm)))

open ManifoldSanity in
/-- Two product arcs closed at both ends give the product field of one arc closed up. -/
theorem closeUp_two_arcs (S : SystemOfFields n) (hn : 0 < n) (c : S.Field point)
    (w w' : S.Field circle) (h₁ : S.glue closeUp (S.map pointArc (S.prod point hn c)) = some w)
    (h₂ : S.glue joinBoth (S.map twoArcs (S.sumEquiv _ _ (S.prod point hn c, S.prod point hn c))) =
      some w') : w = w' := by
  refine glue_glue n S joinArcs closeUp joinBoth (fun _ => rfl) _ _ w w' ?_ h₁ h₂
  rw [S.glue_map halves joinArcs twoArcs pointArc ?_,
    (prod_point_halves n S hn c _ _).2 ⟨rfl, rfl⟩]
  · rfl
  exact fun p => (pointArc.apply_symm_apply _).symm

open TensorProduct in
/-- Linearised, the fields on a disjoint union with boundary condition `c ⊔ d` are the tensor
product of those with `c` and those with `d`. -/
theorem exists_tensorProduct_equiv (S : SystemOfFields n) (K : Type) [CommRing K] {k : ℕ}
    (X Z : Manifold (k + 1)) (c : S.Field X.boundary) (d : S.Field Z.boundary) :
    ∃ e : ({x // S.bd x = c} →₀ K) ⊗[K] ({z // S.bd z = d} →₀ K) ≃ₗ[K]
        ({w : S.Field (X.sum Z) //
          S.bd w = S.map (X.boundarySum Z) (S.sumEquiv _ _ (c, d))} →₀ K),
      ∀ x z, ∃ w, w.1 = S.sumEquiv X Z (x.1, z.1) ∧
        e (Finsupp.single x 1 ⊗ₜ Finsupp.single z 1) = Finsupp.single w 1 := by
  let ι : {x // S.bd x = c} × {z // S.bd z = d} ≃
      {w : S.Field (X.sum Z) // S.bd w = S.map (X.boundarySum Z) (S.sumEquiv _ _ (c, d))} :=
    (Equiv.subtypeProdEquivProd (p := fun x => S.bd x = c) (q := fun z => S.bd z = d)).symm.trans
      ((S.sumEquiv X Z).subtypeEquiv fun p => by
        rw [S.bd_sumEquiv X Z p.1 p.2, (S.map _).injective.eq_iff,
          (S.sumEquiv _ _).injective.eq_iff, Prod.mk.injEq])
  refine ⟨(finsuppTensorFinsupp' K _ _).trans (Finsupp.domLCongr ι),
    fun x z => ⟨ι (x, z), rfl, ?_⟩⟩
  simp

open ManifoldSanity in
/-- Restricting to a piece asks for no cut inside the rest: with operations that glue along empty
seams only, the field on the circle restricts to the empty piece. -/
theorem restrictsTo_of_isEmpty (E : Manifold 1) [IsEmpty E] (i : C(E, circle)) :
    FieldOps.RestrictsTo (F := fun {k} (_ : Manifold k) => Unit) (fun _ => Equiv.refl Unit)
      (fun g _ => if IsEmpty g.seam then some () else none) (fun _ _ => Equiv.punitProd Unit)
      () i () := by
  have key : ∀ {k : ℕ} {X W : Manifold k} (h : GluingSequence X W), Function.Injective h.proj →
      ∀ x : Unit, FieldOps.glueAlong (F := fun {k} (_ : Manifold k) => Unit)
        (fun _ => Equiv.refl Unit) (fun g _ => if IsEmpty g.seam then some () else none) h x =
          some () := by
    intro k X W h
    induction h with
    | homeo e => exact fun _ _ => rfl
    | glue g h ih =>
      intro hinj x
      have hg : IsEmpty g.seam := ⟨fun p => Set.disjoint_left.1 g.disjoint_range ⟨p, rfl⟩ ⟨p,
        Subtype.ext (hinj (congrArg h.proj
          ((g.proj_eq_iff _ _).2 (Or.inr ⟨p, Or.inr ⟨rfl, rfl⟩⟩))))⟩⟩
      show Option.bind (if IsEmpty g.seam then some () else none) _ = _
      rw [if_pos hg]
      refine ih (fun a b hab => ?_) ()
      obtain ⟨a, rfl⟩ := g.proj_surjective a
      obtain ⟨b, rfl⟩ := g.proj_surjective b
      exact congrArg g.proj (hinj hab)
  intro R h _ hR
  refine ⟨(), key h (fun a b e => ?_) _⟩
  rcases a with a | a
  · exact isEmptyElim a
  rcases b with b | b
  · exact isEmptyElim b
  exact congrArg Sum.inr (hR e)

/-! ### Labelled points -/

section Points

open Set ManifoldSanity PointModel

/-- Pictures: finitely many labelled points in curves are a system of fields, and such a field
splits along a cut exactly if no point lies on the cut. -/
theorem points_split_iff {L : Type} {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W)
    (w : (points L).Field W) :
    (∃ x, (points L).glue g x = some w) ↔ ∀ p, w.1 (g.proj (g.fst p).1) = none :=
  exists_glue_eq_some_iff g w

/-- Each label is carried by some configuration: one point, at the cut of the circle. -/
def pointAtCut {L : Type} (a : L) : (points L).Field circle :=
  ⟨fun x => if x = closeUp.proj (closeUp.fst PUnit.unit).1 then some a else none, le_rfl,
    (finite_singleton (closeUp.proj (closeUp.fst PUnit.unit).1)).subset fun x hx => by
      by_contra h
      exact hx (if_neg h),
    fun x _ hx => (inferInstance : IsEmpty circle.boundary).false ⟨x, hx⟩⟩

/-- The configuration with one point at the cut does not split there. -/
theorem pointAtCut_not_split {L : Type} (a : L) (x : (points L).Field interval) :
    (points L).glue closeUp x ≠ some (pointAtCut a) := fun hx => by
  have h := (exists_glue_eq_some_iff closeUp _).1 ⟨x, hx⟩ PUnit.unit
  have h' : (pointAtCut a).1 (closeUp.proj (closeUp.fst PUnit.unit).1) = some a := if_pos rfl
  exact Option.some_ne_none a (h'.symm.trans h)

/-- Not every field splits along every cut. -/
theorem exists_not_split :
    ∃ (S : SystemOfFields 1) (w : S.Field circle), ∀ x, S.glue closeUp x ≠ some w :=
  ⟨points Unit, pointAtCut (), pointAtCut_not_split ()⟩

/-- A configuration on the circle is moved off the cut by an isotopy. -/
theorem points_exists_isotopic_split {L : Type} (w : (points L).Field circle) :
    ∃ e : circle ≃ₜ circle, IsIsotopicRelBoundary e ∧
      ∃ x, (points L).glue closeUp x = some ((points L).map e w) := by
  obtain ⟨e, he, -, hav⟩ := exists_isotopic_avoid circle w.2.2.1 (finite_range_seam closeUp)
    (O := univ) Filter.univ_mem
  refine ⟨e, he, (exists_glue_eq_some_iff closeUp _).2 fun p => by_contra fun h => ?_⟩
  have h : w.1 (e.symm (closeUp.proj (closeUp.fst p).1)) ≠ none := h
  exact hav _ h (w.2.2.2 _ h) (by rw [e.apply_symm_apply]; exact ⟨p, rfl⟩)

end Points

/-- An isotopy relative to the boundary fixes the boundary, so it keeps the boundary value of every
field. -/
theorem isotopy_fixes_boundary {k : ℕ} {M : Manifold (k + 1)} (e : M ≃ₜ M)
    (h : IsIsotopicRelBoundary e) :
    (∀ p : M.boundary, e p.1 = p.1) ∧
      ∀ (m : ℕ) (S : SystemOfFields m) (x : S.Field M), S.bd (S.map e x) = S.bd x :=
  ⟨fun p => let ⟨_, _, _, h1, hb⟩ := h; (h1 p.1).symm.trans (hb 1 p),
    fun _ S x => QuantisationTheory.BlobFields.bd_map_of_isIsotopicRelBoundary S h x⟩

/-- A product field does not see the direction of the interval. -/
theorem prod_reversed (S : SystemOfFields n) {k : ℕ} (Y : Manifold k) (hk : k < n)
    (c : S.Field Y) :
    S.map (((Homeomorph.refl Y).prodCongr unitInterval.symmHomeomorph :
      Y.prodInterval ≃ₜ Y.prodInterval)) (S.prod Y hk c) = S.prod Y hk c :=
  QuantisationTheory.BlobFields.map_prod_symm S Y hk c

open ManifoldSanity in
/-- On the circle every field splits at a given point up to extended isotopy. -/
theorem exists_split_circle (S : SystemOfFields 1) (w : S.Field circle) :
    ∃ w' x, S.ExtendedIsotopic w w' ∧ S.glue closeUp x = some w' :=
  S.exists_extendedIsotopic_glue closeUp noPoints closeUpEnds noBoundary closeUpEnds_proj
    isEmptyElim w ((S.map _).symm (S.bd w)) (congrArg some (Equiv.apply_symm_apply _ _))

open ManifoldSanity in
/-- Fields that glue agree on the two copies of the seam, in every system: if the boundary value
of a field on the interval is `a` at one end and `b` at the other and the field closes up, `a = b`. -/
theorem eq_at_ends_of_glue (S : SystemOfFields n) (x : S.Field interval) (w : S.Field circle)
    (hw : S.glue closeUp x = some w) (a b : S.Field closeUp.seam) (r : S.Field noPoints)
    (hab : S.glueAlong closeUpEnds (S.sumEquiv _ _ (S.sumEquiv _ _ (a, b), r)) =
      some (S.bd x)) : a = b := by
  obtain ⟨c, r', hc⟩ := S.exists_split_of_isSome_glue closeUp noPoints closeUpEnds closeUpEnds_proj
    (Function.injective_of_subsingleton _) x (Option.isSome_of_eq_some hw)
  have h := (S.sumEquiv _ _).injective ((S.map _).injective (Option.some.inj (hab.trans hc.symm)))
  obtain ⟨ha, hb⟩ := Prod.ext_iff.1 ((S.sumEquiv _ _).injective (Prod.ext_iff.1 h).1)
  exact ha.trans hb.symm

open ManifoldSanity in
/-- Any finitely many fields on the circle split at the given point after one common
homeomorphism. -/
theorem exists_common_split (S : SystemOfFields 1) {m : ℕ} (w : Fin m → S.Field circle) :
    ∃ e : circle ≃ₜ circle, ∀ i, ∃ x,
      S.glueAlong (.glue closeUp (.homeo e)) x = some (w i) := by
  have : Nonempty {f : C(circle, circle) // IsHomeomorph f} :=
    ⟨⟨ContinuousMap.id _, IsHomeomorph.id⟩⟩
  exact (S.exists_dense_splittable closeUp noPoints closeUpEnds noBoundary closeUpEnds_proj
    isEmptyElim m w).nonempty.elim fun f hf => ⟨f.2.homeomorph, hf⟩

/-! ### Surfaces -/

section Surfaces

open Set ManifoldSanity ChainFactorization.BlobGluing QuantisationTheory.BlobPoints

/-- Maps to a space split along every cut. -/
theorem maps_split {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) (w : (maps n T).Field W) :
    ∃ x, (maps n T).glue g x = some w :=
  ⟨⟨w.1.comp g.proj, w.2⟩, glueMaps_eq_some.2 fun _ => rfl⟩

/-- In dimension two there are systems of fields of pictures: on the torus cut along a circle
some field does not split, and each field splits after an isotopy. -/
theorem exists_torus_not_split :
    ∃ S : SystemOfFields 2, (∃ w : S.Field torus, ∀ x, S.glue closeTube x ≠ some w) ∧
      ∀ w : S.Field torus, ∃ e : torus ≃ₜ torus, IsIsotopicRelBoundary e ∧
        ∃ x, S.glue closeTube x = some (S.map e w) :=
  exists_fields_not_split closeTube (p := (0 : UnitAddCircle))
    (mem_inner_of_homeomorph_torus ((AddCircle.homeomorphCircle one_ne_zero).prodCongr
      (AddCircle.homeomorphCircle one_ne_zero)) _)

/-- Gluing with corners: on the cylinder cut along an arc between its two ends some field of a
two-dimensional system does not split, and each splits after an isotopy. -/
theorem exists_cylinder_not_split :
    ∃ S : SystemOfFields 2, (∃ w : S.Field cylinder, ∀ x, S.glue rollUp x ≠ some w) ∧
      ∀ w : S.Field cylinder, ∃ e : cylinder ≃ₜ cylinder, IsIsotopicRelBoundary e ∧
        ∃ x, S.glue rollUp x = some (S.map e w) := by
  refine exists_fields_not_split rollUp
    (p := (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) fun h => ?_
  rcases (TopManifold.IsTopologicalManifold.boundary_prod_unitInterval
    (k := 1) circle.isTopologicalManifold).subset h with h | h
  · exact isEmpty_boundary_circle.false ⟨_, h⟩
  · rcases h with h | h
    all_goals
      have h' : (1 / 2 : ℝ) = _ := congrArg Subtype.val h
      norm_num at h'

/-- Labelled points in manifolds of any dimension split along a cut exactly when they lie off it,
and on curves they are the labelled points in curves. -/
theorem pointsIn_split_iff {L : Type} (m : ℕ) {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W)
    (w : (pointsIn m L).Field W) (Z : Manifold k) :
    ((∃ x, (pointsIn m L).glue g x = some w) ↔ ∀ p, w.1 (g.proj (g.fst p).1) = none) ∧
      Nonempty ((pointsIn 0 L).Field Z ≃ (PointModel.points L).Field Z) :=
  ⟨exists_glue_eq_some_iff g w, nonempty_equiv_points Z⟩

end Surfaces

/-- In every system of fields a field restricts to an empty piece: decompositions whose rest is
embedded cut nothing, whatever cuts the field fails to split along. -/
theorem restrictsTo_empty (S : SystemOfFields n) {k : ℕ} {X E : Manifold k} [IsEmpty E]
    (i : C(E, X)) (d : S.Field X) (a : S.Field E) :
    FieldOps.RestrictsTo S.map S.glue S.sumEquiv d i a := by
  have key : ∀ {k : ℕ} {Z W : Manifold k} (h : GluingSequence Z W), Function.Injective h.proj →
      ∀ w : S.Field W, ∃ z, S.glueAlong h z = some w := by
    intro k Z W h
    induction h with
    | homeo e => exact fun _ w => ⟨(S.map e).symm w, congrArg some (Equiv.apply_symm_apply _ _)⟩
    | @glue k Z V W g h ih =>
      intro hinj w
      have : IsEmpty g.seam := ⟨fun p => Set.disjoint_left.1 g.disjoint_range ⟨p, rfl⟩ ⟨p,
        Subtype.ext (hinj (congrArg h.proj
          ((g.proj_eq_iff _ _).2 (Or.inr ⟨p, Or.inr ⟨rfl, rfl⟩⟩))))⟩⟩
      have hg : Function.Injective g.proj := fun a b hab => hinj (congrArg h.proj hab)
      let e : Z ≃ₜ V := Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective g.proj ⟨hg, g.proj_surjective⟩) g.proj.continuous
      obtain ⟨v, hv⟩ := ih (fun a b hab => by
        obtain ⟨a, rfl⟩ := g.proj_surjective a
        obtain ⟨b, rfl⟩ := g.proj_surjective b
        exact congrArg g.proj (hinj hab)) w
      exact ⟨(S.map e).symm v, Option.bind_eq_some_iff.2 ⟨v,
        (glue_of_isEmpty_seam n S g e (fun _ => rfl) _).trans
          (congrArg some (Equiv.apply_symm_apply _ _)), hv⟩⟩
  intro R h _ hR
  obtain ⟨z, hz⟩ := key h (fun p q e => by
    rcases p with p | p
    · exact isEmptyElim p
    rcases q with q | q
    · exact isEmptyElim q
    exact congrArg Sum.inr (hR e)) d
  obtain ⟨⟨b, r⟩, rfl⟩ := (S.sumEquiv E R).surjective z
  have hk : k ≤ n := not_lt.1 fun hk => (S.isEmpty_field X hk).false d
  obtain ⟨u⟩ := S.nonempty_unique_field E hk ‹_›
  exact ⟨r, by rw [(u.uniq a).trans (u.uniq b).symm]; exact hz⟩

open ManifoldSanity in
/-- A field that does not split at the cut of the circle still restricts to every empty piece: a
point at the cut does, as the cut lies inside the rest. -/
theorem exists_not_split_restrictsTo_empty :
    ∃ (S : SystemOfFields 1) (w : S.Field circle), (∀ x, S.glue closeUp x ≠ some w) ∧
      ∀ (E : Manifold 1) [IsEmpty E] (i : C(E, circle)) (a : S.Field E),
        FieldOps.RestrictsTo S.map S.glue S.sumEquiv w i a :=
  let ⟨S, w, hw⟩ := exists_not_split
  ⟨S, w, hw, fun _ _ i a => restrictsTo_empty 1 S i w a⟩

open ManifoldSanity in
/-- Restriction is no empty condition: the configuration with one point at the cut restricts to no
field on the interval closed up there, whatever that field is. -/
theorem exists_not_restrictsTo :
    ∃ (S : SystemOfFields 1) (w : S.Field circle), ∀ a : S.Field interval,
      ¬ FieldOps.RestrictsTo S.map S.glue S.sumEquiv w closeUp.proj a := by
  let E : Manifold 1 := ⟨Empty, ⟨inferInstance, inferInstance, isEmptyElim⟩⟩
  have : IsEmpty E := inferInstanceAs (IsEmpty Empty)
  have hw : (pointAtCut ()).1 (closeUp.proj (closeUp.fst PUnit.unit).1) = some () := if_pos rfl
  exact ⟨PointModel.points Unit, pointAtCut (),
    QuantisationTheory.BlobRestrict.not_restrictsTo_closeUp E (pointAtCut ())
      (by rw [hw]; exact Option.some_ne_none ())⟩

/-! ### Collar maps -/

/-- A collar map that keeps the boundary value is an extended isotopy. -/
theorem extendedIsotopic_of_isCollarImage (S : SystemOfFields n) {k : ℕ} {M : Manifold (k + 1)}
    {x y : S.Field M} (h : S.IsCollarImage x y) (hbd : S.bd x = S.bd y) :
    S.ExtendedIsotopic x y :=
  Relation.EqvGen.rel _ _ ⟨hbd, Or.inr h⟩

/-- Shrinking the collar at the end of the interval compresses a map to the first half and holds
its end value on the second. -/
theorem isCollarImage_shrink (x : (maps 1 T).Field ManifoldSanity.interval) :
    (maps 1 T).IsCollarImage x ⟨x.1.comp (⟨fun t : unitInterval => ⟨min (2 * (t : ℝ)) 1,
        le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩, by fun_prop⟩ :
          C(unitInterval, unitInterval)), le_rfl⟩ := by
  let u : C(Set.Icc (0 : ℝ) 2, unitInterval) :=
    ⟨fun w => ⟨min (w : ℝ) 1, le_min w.2.1 zero_le_one, min_le_right _ _⟩, by fun_prop⟩
  refine ⟨shrink, Nat.one_pos,
    ⟨⟨fun _ => x.1 (1 : unitInterval), continuous_const⟩, Nat.zero_le 1⟩,
    ⟨x.1.comp u, le_rfl⟩, glueMaps_eq_some.2 fun p => ?_, MapField.ext fun t => ?_⟩
  · rcases p with (t : unitInterval) | ⟨⟨⟩, (t : unitInterval)⟩
    · refine congrArg x.1 (Subtype.ext ?_)
      show min ((t : unitInterval) : ℝ) 1 = ((t : unitInterval) : ℝ)
      exact min_eq_left (t : unitInterval).2.2
    · refine congrArg x.1 (Subtype.ext ?_)
      show min (1 + ((t : unitInterval) : ℝ)) 1 = 1
      exact min_eq_right (by linarith [(t : unitInterval).2.1])
  · revert t
    intro (t : unitInterval)
    refine congrArg x.1 (Subtype.ext ?_)
    show min ((2 - 0) * (t : ℝ) + 0) 1 = min (2 * (t : ℝ)) 1
    norm_num

/-- Some collar map moves some field. -/
theorem exists_isCollarImage_ne :
    ∃ (S : SystemOfFields 1) (x y : S.Field ManifoldSanity.interval),
      S.IsCollarImage x y ∧ x ≠ y := by
  let x : (maps 1 ℝ).Field ManifoldSanity.interval :=
    ⟨(⟨Subtype.val, continuous_subtype_val⟩ : C(unitInterval, ℝ)), le_rfl⟩
  refine ⟨_, x, _, isCollarImage_shrink ℝ x, fun h => ?_⟩
  have := congrArg (fun f : (maps 1 ℝ).Field ManifoldSanity.interval =>
    f.1 (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) h
  change (1 / 2 : ℝ) = min (2 * (1 / 2 : ℝ)) 1 at this
  norm_num at this

/-- Extended isotopy compresses an injective map to one that is constant on a half. -/
theorem exists_extendedIsotopic_not_injective :
    ∃ x y : (maps 1 ℝ).Field ManifoldSanity.interval, (maps 1 ℝ).ExtendedIsotopic x y ∧
      Function.Injective x.1 ∧ ¬Function.Injective y.1 := by
  let x : (maps 1 ℝ).Field ManifoldSanity.interval :=
    ⟨(⟨Subtype.val, continuous_subtype_val⟩ : C(unitInterval, ℝ)), le_rfl⟩
  refine ⟨x, _, extendedIsotopic_of_isCollarImage 1 _ (isCollarImage_shrink ℝ x)
    (MapField.ext fun ⟨(t : unitInterval), ht⟩ => ?_), Subtype.val_injective, fun h => ?_⟩
  · have ht : t ∈ TopManifold.boundary 1 unitInterval := ht
    rw [TopManifold.boundary_unitInterval] at ht
    show (t : ℝ) = min (2 * (t : ℝ)) 1
    rcases ht with rfl | rfl <;> norm_num
  · have h := @h (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) (1 : unitInterval) (by
      show min (2 * (1 / 2 : ℝ)) 1 = min (2 * ((1 : unitInterval) : ℝ)) 1
      norm_num)
    have h' := congrArg (fun t : unitInterval => (t : ℝ)) h
    norm_num at h'

/-- A collar map keeps the image of a map. -/
theorem range_eq_of_isCollarImage {k : ℕ} {M : Manifold (k + 1)} {x y : (maps n T).Field M}
    (h : (maps n T).IsCollarImage x y) : Set.range y.1 = Set.range x.1 := by
  obtain ⟨C, hk, c, z, hz, rfl⟩ := h
  have hz := glueMaps_eq_some.1 hz
  refine (C.homeo.symm.surjective.range_comp z.1).trans (Set.Subset.antisymm ?_ ?_)
  · refine Set.range_subset_iff.2 fun w => ?_
    obtain ⟨u, rfl⟩ := C.attach.proj_surjective w
    rcases u with m | ⟨p, t⟩
    · exact ⟨m, (hz (Sum.inl m)).symm⟩
    · exact ⟨(C.incl p).1, ((hz (Sum.inl (C.incl p).1)).symm.trans
        ((congrArg z.1 (collaringHomeo_seam C p)).trans (hz (Sum.inr (p, 0))))).trans
          (hz (Sum.inr (p, t))).symm⟩
  · exact Set.range_subset_iff.2 fun m => ⟨_, hz (Sum.inl m)⟩

/-- Extended isotopy keeps the image of a map. -/
theorem range_eq_of_extendedIsotopic {k : ℕ} {M : Manifold (k + 1)} {x y : (maps n T).Field M}
    (h : (maps n T).ExtendedIsotopic x y) : Set.range y.1 = Set.range x.1 := by
  induction h with
  | rel x y h =>
    rcases h.2 with ⟨e, -, rfl⟩ | hC
    · exact e.symm.surjective.range_comp x.1
    · exact range_eq_of_isCollarImage n T hC
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih'.trans ih

/-- Extended isotopy is finer than having one boundary value: maps to the line with equal values
at the ends of the interval need not be extended isotopic. -/
theorem exists_bd_eq_not_extendedIsotopic :
    ∃ (S : SystemOfFields 1) (M : Manifold 1) (x y : S.Field M),
      S.bd x = S.bd y ∧ ¬ S.ExtendedIsotopic x y := by
  refine ⟨maps 1 ℝ, ManifoldSanity.interval, ⟨⟨fun _ => 0, continuous_const⟩, le_rfl⟩,
    ⟨⟨fun t : unitInterval => (t : ℝ) * (1 - t), by fun_prop⟩, le_rfl⟩,
    MapField.ext fun ⟨(t : unitInterval), ht⟩ => ?_, fun h => ?_⟩
  · have ht : t ∈ TopManifold.boundary 1 unitInterval := ht
    rw [TopManifold.boundary_unitInterval] at ht
    show (0 : ℝ) = (t : ℝ) * (1 - t)
    rcases ht with rfl | rfl <;> norm_num
  · obtain ⟨_, hs⟩ := (range_eq_of_extendedIsotopic 1 ℝ h).subset
      ⟨(⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval), rfl⟩
    change (0 : ℝ) = 1 / 2 * (1 - 1 / 2) at hs
    norm_num at hs

/-- On a closed manifold extended isotopy does not change a map to a discrete space. -/
theorem eq_of_extendedIsotopic_discrete [DiscreteTopology T] {k : ℕ} {M : Manifold (k + 1)}
    [IsEmpty M.boundary] {x y : (maps n T).Field M} (h : (maps n T).ExtendedIsotopic x y) :
    x = y := by
  induction h with
  | rel x y h =>
    rcases h.2 with ⟨e, ⟨H, -, h0, h1, -⟩, rfl⟩ | ⟨C, hk, c, z, hz, rfl⟩
    · refine MapField.ext fun q => ?_
      have hconst := ((IsLocallyConstant.iff_continuous _).2
        (x.1.continuous.comp (H.continuous.comp (Continuous.prodMk_left (e.symm q)))))
        |>.apply_eq_of_preconnectedSpace (0 : unitInterval) 1
      change x.1 (H (0, e.symm q)) = x.1 (H (1, e.symm q)) at hconst
      rw [h0, h1, e.apply_symm_apply] at hconst
      exact hconst.symm
    · have hb : IsEmpty C.base := ⟨fun p => isEmptyElim (C.incl p)⟩
      refine MapField.ext fun q => ?_
      refine (glueMaps_eq_some.1 hz (Sum.inl q)).symm.trans (congrArg z.1 ?_)
      exact (C.homeo.eq_symm_apply).2 (collaringHomeo_isEmpty_base C hb q)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

open ManifoldSanity in
/-- A homeomorphism that fixes the boundary need be no isotopy: exchanging two circles changes a
field to one that is not extended isotopic to it. -/
theorem exists_fixed_boundary_not_extendedIsotopic :
    ∃ (S : SystemOfFields 1) (M : Manifold 1) (x : S.Field M) (e : M ≃ₜ M),
      (∀ p : M.boundary, e p.1 = p.1) ∧ ¬ S.ExtendedIsotopic x (S.map e x) := by
  have hM : IsEmpty (circle.sum circle).boundary :=
    haveI : IsEmpty (circle.boundary.sum circle.boundary) :=
      inferInstanceAs (IsEmpty (circle.boundary ⊕ circle.boundary))
    (Manifold.boundarySum circle circle).symm.toEquiv.isEmpty
  let x : (maps 1 Bool).Field (circle.sum circle) :=
    ⟨⟨Sum.elim (fun _ => true) (fun _ => false),
      continuous_sumElim.2 ⟨continuous_const, continuous_const⟩⟩, le_rfl⟩
  refine ⟨maps 1 Bool, circle.sum circle, x, Homeomorph.sumComm circle circle,
    fun p => isEmptyElim p, fun h => ?_⟩
  exact Bool.noConfusion (congrArg
    (fun f : (maps 1 Bool).Field (circle.sum circle) => f.1 (Sum.inl (0 : UnitAddCircle)))
      (eq_of_extendedIsotopic_discrete 1 Bool h))

/-- Every collaring homeomorphism carries every map to some map: the restriction to the part of
the boundary always extends along the collar. -/
theorem maps_exists_isCollarImage {k : ℕ} {M : Manifold (k + 1)} (hk : k + 1 ≤ n)
    (C : CollaringHomeo M) (x : (maps n T).Field M) : ∃ y, (maps n T).IsCollarImage x y := by
  let c : (maps n T).Field C.base :=
    ⟨x.1.comp ((⟨Subtype.val, continuous_subtype_val⟩ : C(M.boundary, M)).comp C.incl),
      (Nat.le_succ k).trans hk⟩
  obtain ⟨z, hz⟩ := (exists_glueMaps_iff C.attach
    ((maps n T).sumEquiv _ _ (x, (maps n T).prod C.base hk c))).2 fun s => by
      obtain ⟨p, rfl⟩ := C.seamEquiv.surjective s
      rw [C.attach_fst, C.attach_snd]
      rfl
  exact ⟨_, C, hk, c, z, hz, rfl⟩

/-- No collar map turns the constant `0` into the constant `1`. -/
theorem not_isCollarImage_const :
    ¬(maps 1 ℝ).IsCollarImage (M := ManifoldSanity.interval)
      ⟨⟨fun _ => 0, continuous_const⟩, le_rfl⟩ ⟨⟨fun _ => 1, continuous_const⟩, le_rfl⟩ :=
  fun h => by
    obtain ⟨_, h0⟩ := (range_eq_of_isCollarImage 1 ℝ h).subset ⟨(0 : unitInterval), rfl⟩
    exact zero_ne_one (α := ℝ) h0

end BlobComplex.FieldsSanity

end
