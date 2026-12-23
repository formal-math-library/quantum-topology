import Canon.ClassicalLanglands.DiscAroundTuple
import Canon.ClassicalLanglands.GraphNeighbourhood.Sanity
import Canon.ClassicalLanglands.MarkedPoints
import Canon.Lemmas.LanglandsTheory.GraphUnion.Incidence
import Canon.Lemmas.FurtherNotions.MovingPoints.AffineLine
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# Tests of moving tuples of points

The formal completion of the graphs is compared with their infinitesimal neighbourhoods: on affine test
schemes it is their union, and on reduced ones the union of the graphs. The incidence over a tuple is the
completion of its graphs.
-/

namespace ClassicalLanglands.MarkedPointsSanity

universe u

open CategoryTheory AlgebraicGeometry Opposite

variable {B : Scheme.{u}} {X : Over B} {ι κ μ : Type u}

/-- Tuples indexed by a point are points of `X`. -/
theorem markedPoints_unit (S : (Over B)ᵒᵖ) (x : S.unop ⟶ X) :
    ∃! p : (markedPoints X PUnit.{u + 1}).obj S, p PUnit.unit = x :=
  ⟨fun _ ↦ x, rfl, fun _ hp ↦ funext fun _ ↦ hp⟩

/-- The tuples are the points of the power of `X` over the base, wherever there is one. -/
theorem markedPoints_power {c : Limits.Fan fun _ : ι ↦ X} (hc : Limits.IsLimit c) (S : (Over B)ᵒᵖ) :
    Function.Bijective fun f : S.unop ⟶ c.pt ↦ markedPointsMk X fun i ↦ f ≫ c.proj i :=
  ⟨fun _ _ h ↦ hc.hom_ext fun i ↦ congrFun h i.as,
    fun x ↦ ⟨Limits.Fan.IsLimit.lift hc x, funext fun i ↦ Limits.Fan.IsLimit.fac hc x i⟩⟩

/-- Points are points over the base: the base itself has only one point with values in each test
scheme over it. -/
theorem markedPoints_base (S : (Over B)ᵒᵖ) :
    Subsingleton ((markedPoints (Over.mk (𝟙 B)) ι).obj S) :=
  ⟨fun x y ↦ funext fun i ↦ Over.OverMorphism.ext
    (((Category.comp_id _).symm.trans (Over.w (x i))).trans
      ((Category.comp_id _).symm.trans (Over.w (y i))).symm)⟩

/-- Restriction of tuples is composition in each entry, and the diagonals follow composition of
maps of labels contravariantly. -/
theorem markedPoints_maps {S S' : (Over B)ᵒᵖ} (a : S ⟶ S') (x : (markedPoints X μ).obj S)
    (φ : ι → κ) (ψ : κ → μ) (i : ι) :
    (markedPoints X μ).map a x (ψ (φ i)) = a.unop ≫ x (ψ (φ i)) ∧
      (markedPointsDiagonal X φ).app S ((markedPointsDiagonal X ψ).app S x) i = x (ψ (φ i)) ∧
      markedPointsDiagonal X ψ ≫ markedPointsDiagonal X φ = markedPointsDiagonal X (ψ ∘ φ) :=
  ⟨rfl, rfl, rfl⟩

/-- Each marked point gives a point of the incidence over its tuple. -/
theorem markedIncidence_point (S : (Over B)ᵒᵖ) (x : (markedPoints X ι).obj S) (i : ι) :
    ∃ p : (markedIncidence X ι).obj S,
      (markedIncidenceProj X).app S p = x ∧ p.1.2 = x i :=
  ⟨⟨(x, x i), fun t ↦ ⟨i, by simp⟩⟩, rfl, rfl⟩

/-- The incidence is a subpresheaf of the tuples with one entry more: along a map of test schemes the
tuple and the point near it are restricted alike. -/
theorem markedIncidence_subpresheaf : ∃ f : markedIncidence X ι ⟶ markedPoints X (Option ι),
    f ≫ markedPointsDiagonal X some = markedIncidenceProj X ∧
      ∀ S, Function.Injective (f.app S) ∧ ∀ p, f.app S p none = p.1.2 := by
  refine ⟨{ app S := ↾fun p ↦ markedPointsMk X fun i ↦ i.elim p.1.2 p.1.1
            naturality _ _ a := ?_ }, rfl, fun S ↦ ⟨fun p q h ↦ ?_, fun _ ↦ rfl⟩⟩
  · ext p
    funext i
    cases i <;> rfl
  · exact Subtype.ext (Prod.ext (funext fun i ↦ congrFun h (some i)) (congrFun h none))

/-- With no marked point only the empty test scheme has a point in the incidence. -/
theorem markedIncidence_empty (S : (Over B)ᵒᵖ) (p : (markedIncidence X PEmpty.{u + 1}).obj S) :
    IsEmpty S.unop.left :=
  ⟨fun t ↦ (p.2 t).choose.elim⟩

/-- Over the spectrum of a field the fibre of the incidence consists of the marked points. -/
theorem markedIncidence_field {K : Type u} [Field K] (a : Spec (.of K) ⟶ B)
    (p : (markedIncidence X ι).obj (op (Over.mk a))) : ∃ i, p.1.2 = p.1.1 i := by
  obtain ⟨i, hi⟩ := p.2 (default : Spec (.of K))
  have : IsIso ((Spec (.of K)).fromSpecResidueField default) := by
    have : IsClosedImmersion ((Spec (.of K)).fromSpecResidueField default) :=
      .of_isPreimmersion _ (isClosed_discrete _)
    have : Surjective ((Spec (.of K)).fromSpecResidueField default) :=
      ⟨fun x ↦ ⟨default, Subsingleton.elim _ _⟩⟩
    exact isIso_of_isClosedImmersion_of_surjective _
  refine ⟨i, Over.OverMorphism.ext ?_⟩
  rw [← cancel_epi ((Spec (.of K)).fromSpecResidueField default)]
  simpa using hi

/-- The disjoint locus forgets to the tuple indexed by the union; it excludes equal points. -/
theorem disjointMarkedPoints_spec (S : (Over B)ᵒᵖ) [Nonempty S.unop.left]
    (p : (disjointMarkedPoints X ι κ).obj S) (i : ι) (j : κ) :
    (disjointMarkedPointsι X).app S p (.inl i) = p.1.1 i ∧
      (disjointMarkedPointsι X).app S p (.inr j) = p.1.2 j ∧ p.1.1 i ≠ p.1.2 j := by
  refine ⟨rfl, rfl, fun h ↦ p.2 j (Classical.arbitrary _) i ?_⟩
  simp [h]

/-- Along a surjection of labels the incidence over a diagonal tuple is that over the tuple. -/
theorem markedIncidenceDiagonal_cartesian (φ : ι → κ) (hφ : Function.Surjective φ)
    (S : (Over B)ᵒᵖ) (x : (markedPoints X κ).obj S) (q : (markedIncidence X ι).obj S)
    (h : (markedIncidenceProj X).app S q = (markedPointsDiagonal X φ).app S x) :
    ∃! p : (markedIncidence X κ).obj S, (markedIncidenceProj X).app S p = x ∧
      (markedIncidenceDiagonal X φ hφ).app S p = q := by
  have h' : q.1.1 = x ∘ φ := h
  refine ⟨⟨(x, q.1.2), fun t ↦ ?_⟩, ⟨rfl, Subtype.ext (Prod.ext h.symm rfl)⟩, ?_⟩
  · obtain ⟨i, hi⟩ := q.2 t
    exact ⟨φ i, (hi.trans (by rw [h']; rfl) : _)⟩
  · rintro p ⟨hp, hq⟩
    exact Subtype.ext (Prod.ext hp (congrArg (fun r ↦ r.1.2) hq))

/-- Two different points of the base with values in a field form a disjoint pair. -/
theorem disjointMarkedPoints_field {K : Type u} [Field K] (a : Spec (.of K) ⟶ B)
    (x y : Over.mk a ⟶ X) (hxy : x.left ≠ y.left) :
    ∃ p : (disjointMarkedPoints X PUnit.{u + 1} PUnit.{u + 1}).obj (op (Over.mk a)),
      p.1.1 PUnit.unit = x ∧ p.1.2 PUnit.unit = y := by
  refine ⟨⟨(fun _ ↦ x, fun _ ↦ y), fun _ t i h ↦ hxy ?_⟩, rfl, rfl⟩
  have : IsIso ((Spec (.of K)).fromSpecResidueField default) := by
    have : IsClosedImmersion ((Spec (.of K)).fromSpecResidueField default) :=
      .of_isPreimmersion _ (isClosed_discrete _)
    have : Surjective ((Spec (.of K)).fromSpecResidueField default) :=
      ⟨fun x ↦ ⟨default, Subsingleton.elim _ _⟩⟩
    exact isIso_of_isClosedImmersion_of_surjective _
  obtain rfl : t = (default : Spec (.of K)) := Subsingleton.elim (α := Spec (.of K)) _ _
  rw [← cancel_epi ((Spec (.of K)).fromSpecResidueField default)]
  simpa using h.symm

/-- The ring of the two rational points over `ℚ`. -/
noncomputable abbrev twoPointRing : CommRingCat.{0} := CommRingCat.of (ℚ × ℚ)

/-- The endomorphism of the two points that sends both to the one named by `b`. -/
noncomputable def constant (b : Bool) : twoPointRing ⟶ twoPointRing :=
  CommRingCat.ofHom (RingHom.prod (cond b (RingHom.fst ℚ ℚ) (RingHom.snd ℚ ℚ))
    (cond b (RingHom.fst ℚ ℚ) (RingHom.snd ℚ ℚ)))

/-- The structure map of the two points. -/
noncomputable def twoPointStructure : CommRingCat.of ℚ ⟶ twoPointRing :=
  CommRingCat.ofHom (RingHom.prod (RingHom.id ℚ) (RingHom.id ℚ))

/-- The two points over the rationals. -/
noncomputable def twoPoints : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (Spec.map twoPointStructure)

/-- The two constant families of the two points. -/
noncomputable def twoConstants (b : Bool) : twoPoints ⟶ twoPoints :=
  Over.homMk (Spec.map (constant b)) (by
    change Spec.map (constant b) ≫ Spec.map twoPointStructure = Spec.map twoPointStructure
    rw [← Spec.map_comp]
    congr 1
    ext q <;> (cases b <;> rfl))

/-- The union of graphs is taken point by point: the moving point that is the identity of two
points lies in the incidence of the two constant families, though it is neither of them. -/
theorem markedIncidence_two_points :
    ∃ p : (markedIncidence twoPoints Bool).obj (op twoPoints),
      p.1.1 = twoConstants ∧ p.1.2 = 𝟙 twoPoints := by
  refine ⟨⟨(twoConstants, 𝟙 twoPoints), fun (t : Spec twoPointRing) ↦ ?_⟩, rfl, rfl⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective ((Spec twoPointRing).fromSpecResidueField t)
  have hone : φ.hom (1, 0) = 0 ∨ φ.hom (1, 0) = 1 := by
    refine IsIdempotentElem.iff_eq_zero_or_one.mp ?_
    rw [IsIdempotentElem, ← map_mul]
    congr 1
    exact Prod.ext (mul_one _) (mul_zero _)
  refine hone.elim (fun e0 ↦ ⟨false, ?_⟩) fun e1 ↦ ⟨true, ?_⟩
  all_goals
    change (Spec twoPointRing).fromSpecResidueField t ≫ 𝟙 _ =
      (Spec twoPointRing).fromSpecResidueField t ≫ 𝟙 _ ≫ Spec.map (constant _)
    simp only [Category.comp_id, Category.id_comp, ← hφ, ← Spec.map_comp]
    congr 1
    ext a
    change φ.hom a = φ.hom _
  · have hr : ∀ b : ℚ × ℚ, φ.hom b = φ.hom (0, b.2) := fun b ↦ by
      have e : φ.hom b = φ.hom (b * (1, 0)) + φ.hom (b * (0, 1)) := by
        rw [← map_add]
        congr 1
        exact Prod.ext (show b.1 = b.1 * 1 + b.1 * 0 by ring) (show b.2 = b.2 * 0 + b.2 * 1 by ring)
      rw [e, map_mul, e0, mul_zero, zero_add]
      congr 1
      exact Prod.ext (mul_zero _) (mul_one _)
    exact (hr a).trans (hr ((constant false).hom a)).symm
  · have hl : ∀ b : ℚ × ℚ, φ.hom b = φ.hom (b.1, 0) := fun b ↦ by
      have e : φ.hom b = φ.hom b * φ.hom (1, 0) := by rw [e1, mul_one]
      rw [e, ← map_mul]
      congr 1
      exact Prod.ext (mul_one _) (mul_zero _)
    exact (hl a).trans (hl ((constant true).hom a)).symm

/-- Over the two constant families the incidence has at least three points with values in two
points: the two families and the mixed one. -/
theorem markedIncidence_three :
    ∃ p q r : (markedIncidence twoPoints Bool).obj (op twoPoints),
      (markedIncidenceProj twoPoints).app _ p = twoConstants ∧
      (markedIncidenceProj twoPoints).app _ q = twoConstants ∧
      (markedIncidenceProj twoPoints).app _ r = twoConstants ∧ p ≠ q ∧ q ≠ r ∧ p ≠ r := by
  have hc : ∀ i, ∃ p : (markedIncidence twoPoints Bool).obj (op twoPoints),
      p.1.1 = twoConstants ∧ p.1.2 = twoConstants i :=
    fun i ↦ ⟨⟨(twoConstants, twoConstants i), fun t ↦ ⟨i, by simp⟩⟩, rfl, rfl⟩
  obtain ⟨p, hp, hp'⟩ := hc false
  obtain ⟨q, hq, hq'⟩ := hc true
  obtain ⟨r, hr, hr'⟩ := markedIncidence_two_points
  have hne : ∀ (f g : twoPoints ⟶ twoPoints) (φ ψ : twoPointRing ⟶ twoPointRing),
      f.left = Spec.map φ → g.left = Spec.map ψ → φ.hom (1, 0) ≠ ψ.hom (1, 0) → f ≠ g := by
    intro f g φ ψ hf hg h e
    rw [e, hg] at hf
    exact h (congrArg (fun χ ↦ χ.hom ((1 : ℚ), (0 : ℚ))) (Spec.map_injective hf.symm))
  refine ⟨p, q, r, hp, hq, hr,
    fun e ↦ hne _ _ (constant false) (constant true) rfl rfl (fun h ↦ ?_)
      (hp'.symm.trans ((congrArg (fun u ↦ u.1.2) e).trans hq')),
    fun e ↦ hne _ _ (constant true) (𝟙 _) rfl (Spec.map_id _).symm (fun h ↦ ?_)
      (hq'.symm.trans ((congrArg (fun u ↦ u.1.2) e).trans hr')),
    fun e ↦ hne _ _ (constant false) (𝟙 _) rfl (Spec.map_id _).symm (fun h ↦ ?_)
      (hp'.symm.trans ((congrArg (fun u ↦ u.1.2) e).trans hr'))⟩
  · exact (zero_ne_one : (0 : ℚ) ≠ 1) (congrArg Prod.fst h)
  · exact (one_ne_zero : (1 : ℚ) ≠ 0) (congrArg Prod.snd h)
  · exact (zero_ne_one : (0 : ℚ) ≠ 1) (congrArg Prod.fst h)

/-- The affine line over the rationals. -/
noncomputable def affineLine : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : ℚ →+* Polynomial ℚ)))

/-- The rational point with a tangent direction: the spectrum of the dual numbers. -/
noncomputable def tangentVector : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ (DualNumber ℚ))))

/-- The point of the affine line with a dual number as coordinate. -/
noncomputable def lineAt (a : DualNumber ℚ) : tangentVector ⟶ affineLine :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.aeval a).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext (Polynomial.aeval_C a)))

/-- Different coordinates give different points. -/
theorem lineAt_injective : Function.Injective lineAt := fun a b h ↦ by
  have h₁ := Spec.map_injective (congrArg (fun f ↦ f.left) h)
  have h₂ := congrArg (fun φ ↦ φ.hom (Polynomial.X : Polynomial ℚ)) h₁
  simpa using h₂

/-- The incidence contains the formal neighbourhood of the tuple and not only its graphs: over the
dual numbers the points of the line that lie in it over the point `a` are those with the value of
`a`, whatever the derivative. -/
theorem markedIncidence_dualNumbers (a b : DualNumber ℚ) :
    (∃ p : (markedIncidence affineLine PUnit.{1}).obj (op tangentVector),
      p.1.1 = (fun _ ↦ lineAt a) ∧ p.1.2 = lineAt b) ↔ a.fst = b.fst := by
  have key (t : Spec (CommRingCat.of (DualNumber ℚ))) :
      (Spec (CommRingCat.of (DualNumber ℚ))).fromSpecResidueField t ≫ (lineAt b).left =
        (Spec (CommRingCat.of (DualNumber ℚ))).fromSpecResidueField t ≫ (lineAt a).left ↔
      a.fst = b.fst := by
    obtain ⟨φ, hφ⟩ := Spec.map_surjective
      ((Spec (CommRingCat.of (DualNumber ℚ))).fromSpecResidueField t)
    have hε : φ.hom DualNumber.eps = 0 := by
      refine mul_self_eq_zero.1 ?_
      rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
    have hval (c : DualNumber ℚ) : φ.hom c = φ.hom (algebraMap ℚ (DualNumber ℚ) c.fst) := by
      conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq c, DualNumber.inr_eq_smul_eps,
        Algebra.smul_def, map_add, map_mul, hε, mul_zero, add_zero]
      rfl
    have hinj : Function.Injective (φ.hom.comp (algebraMap ℚ (DualNumber ℚ))) :=
      RingHom.injective _
    change _ ≫ Spec.map _ = _ ≫ Spec.map _ ↔ _
    rw [← hφ, ← Spec.map_comp, ← Spec.map_comp]
    refine ⟨fun h ↦ ?_, fun h ↦ congrArg Spec.map ?_⟩
    · have h₂ := congrArg (fun ψ ↦ ψ.hom (Polynomial.X : Polynomial ℚ)) (Spec.map_injective h)
      replace h₂ : φ.hom b = φ.hom a := by simpa using h₂
      rw [hval, hval a] at h₂
      exact (hinj h₂).symm
    · refine CommRingCat.hom_ext (Polynomial.ringHom_ext' (RingHom.ext_rat _ _) ?_)
      change φ.hom (Polynomial.aeval b Polynomial.X) = φ.hom (Polynomial.aeval a Polynomial.X)
      rw [Polynomial.aeval_X, Polynomial.aeval_X, hval, hval a, h]
  refine ⟨?_, fun h ↦ ⟨⟨(fun _ ↦ lineAt a, lineAt b), fun t ↦ ⟨PUnit.unit, ?_⟩⟩, rfl, rfl⟩⟩
  · rintro ⟨p, hp, hq⟩
    obtain ⟨i, hi⟩ := p.2 (Classical.arbitrary (Spec (CommRingCat.of (DualNumber ℚ))))
    rw [hp, hq] at hi
    exact (key _).1 (hi.trans (congrArg _ (Category.id_comp _)))
  · exact ((key t).2 h).trans (congrArg _ (Category.id_comp _).symm)

/-- Over the dual numbers one tuple has different points in its incidence, although the tuple has one
member and the test scheme one point. -/
theorem markedIncidence_thickened :
    ∃ p q : (markedIncidence affineLine PUnit.{1}).obj (op tangentVector),
      (markedIncidenceProj affineLine).app _ p = (markedIncidenceProj affineLine).app _ q ∧
        p ≠ q := by
  obtain ⟨p, hp, hp'⟩ := (markedIncidence_dualNumbers 0 0).2 rfl
  obtain ⟨q, hq, hq'⟩ := (markedIncidence_dualNumbers 0 DualNumber.eps).2 (by simp)
  refine ⟨p, q, hp.trans hq.symm, fun e ↦ ?_⟩
  have h := lineAt_injective (hp'.symm.trans ((congrArg (fun r ↦ r.1.2) e).trans hq'))
  simpa using congrArg TrivSqZeroExt.snd h

/-- On a non-empty test scheme no member of the first family of a disjoint pair equals a member
of the second. -/
theorem disjointMarkedPointsι_ne (S : (Over B)ᵒᵖ) [Nonempty S.unop.left]
    (p : (disjointMarkedPoints X ι κ).obj S) (i : ι) (j : κ) :
    (disjointMarkedPointsι X).app S p (.inl i) ≠ (disjointMarkedPointsι X).app S p (.inr j) :=
  fun h ↦ (disjointMarkedPoints_spec S p i j).2.2 h

section Completion

open CategoryTheory.Limits
open Scheme (IdealSheafData)

variable {S S' : Over B} (x : ι → (S ⟶ X)) (a : S' ⟶ S) (y : S' ⟶ X)

/-- The graphs lie in their completion. -/
theorem graphsCompletion_point (i : ι) :
    LiesInGraphs (fun i ↦ (x i).left) a.left (a ≫ x i).left :=
  fun t ↦ ⟨i, by simp⟩

/-- Whether a point lies in the completion can be seen after restriction along a surjection, as to the
reduced subscheme: the completion is closed under infinitesimal thickenings. -/
theorem graphsCompletion_surjective {S'' : Over B} (b : S'' ⟶ S') [Surjective b.left] :
    LiesInGraphs (fun i ↦ (x i).left) (b ≫ a).left (b ≫ y).left ↔
      LiesInGraphs (fun i ↦ (x i).left) a.left y.left := by
  refine ⟨fun h t ↦ ?_, fun h t ↦ (h (b.left t)).imp fun i hi ↦ by
    simpa using whisker_eq (Spec.map (b.left.residueFieldMap t)) hi⟩
  obtain ⟨s, rfl⟩ := b.left.surjective t
  obtain ⟨i, hi⟩ := h s
  refine ⟨i, ?_⟩
  have : Flat (Spec.map (b.left.residueFieldMap s)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    algebraize [(b.left.residueFieldMap s).hom]
    exact Module.Flat.of_free
  have : Surjective (Spec.map (b.left.residueFieldMap s)) :=
    ⟨fun p ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (Spec.map (b.left.residueFieldMap s))
  rw [← cancel_epi (Spec.map (b.left.residueFieldMap s))]
  simpa using hi

/-- The completion commutes with change of the test scheme. -/
theorem graphsCompletion_baseChange :
    LiesInGraphs (fun i ↦ (a ≫ x i).left) (𝟙 S'.left) y.left ↔
      LiesInGraphs (fun i ↦ (x i).left) a.left y.left :=
  forall_congr' fun t ↦ exists_congr fun i ↦ by simp

/-- The incidence over a tuple is the completion of its graphs. -/
theorem markedIncidence_fibre :
    (∃ p : (markedIncidence X ι).obj (op S'), p.1 = (fun i ↦ a ≫ x i, y)) ↔
      LiesInGraphs (fun i ↦ (x i).left) a.left y.left := by
  rw [← graphsCompletion_baseChange x a y]
  exact ⟨by rintro ⟨⟨_, h⟩, rfl⟩; exact h, fun h ↦ ⟨⟨(fun i ↦ a ≫ x i, y), h⟩, rfl⟩⟩

/-- A point with values in a field lies in the completion exactly when it lies on one of the graphs. -/
theorem graphsCompletion_field {K : Type u} [Field K] (b : Spec (.of K) ⟶ B) (a : Over.mk b ⟶ S)
    (y : Over.mk b ⟶ X) :
    LiesInGraphs (fun i ↦ (x i).left) a.left y.left ↔ ∃ i, y = a ≫ x i := by
  refine ⟨fun h ↦ ?_, fun ⟨i, h⟩ ↦ h ▸ graphsCompletion_point x a i⟩
  obtain ⟨p, hp⟩ := (markedIncidence_fibre x a y).2 h
  obtain ⟨i, hi⟩ := markedIncidence_field b p
  rw [hp] at hi
  exact ⟨i, hi⟩

variable [IsSeparated X.hom]

/-- Around points that nowhere meet the completion is the disjoint union of the completions around each
of them: a connected test scheme lands in exactly one. -/
theorem graphsCompletion_disjoint [Finite ι] [ConnectedSpace S'.left]
    (hx : ∀ i j, i ≠ j → LiesOffGraphs (fun _ : PUnit.{1} ↦ (x i).left) (𝟙 S.left) (x j).left) :
    LiesInGraphs (fun i ↦ (x i).left) a.left y.left ↔
      ∃! i, LiesInGraphs (fun _ : PUnit.{1} ↦ (x i).left) a.left y.left := by
  refine ⟨fun h ↦ ?_, fun ⟨i, h, _⟩ t ↦ ⟨i, (h t).choose_spec⟩⟩
  have hdis {t : S'.left} {i j : ι}
      (hi : S'.left.fromSpecResidueField t ≫ y.left =
        S'.left.fromSpecResidueField t ≫ a.left ≫ (x i).left)
      (hj : S'.left.fromSpecResidueField t ≫ y.left =
        S'.left.fromSpecResidueField t ≫ a.left ≫ (x j).left) : i = j := by
    by_contra hij
    refine (hx i j hij).restrict a.left t PUnit.unit ?_
    simpa using hj.symm.trans hi
  choose f hf using h
  let _ : TopologicalSpace ι := ⊥
  have _ : DiscreteTopology ι := ⟨rfl⟩
  have hc : Continuous f := by
    refine continuous_iff_isClosed.2 fun C _ ↦ ?_
    rw [← Set.biUnion_of_singleton C, Set.preimage_iUnion₂]
    refine C.toFinite.isClosed_biUnion fun i _ ↦ ?_
    have hi : f ⁻¹' {i} = pullback.lift y.left a.left (by simp) ⁻¹' ⋃ _ : PUnit.{1}, Set.range
        (pullback.lift (x i).left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom) := by
      ext t
      rw [Set.mem_preimage, Set.mem_preimage, Set.mem_singleton_iff, Set.iUnion_const,
        GraphNeighbourhoodSanity.mem_range_graph_iff X.hom S.hom _ (by simp)]
      exact ⟨by rintro rfl; exact hf t, fun h ↦ hdis (hf t) h⟩
    rw [hi]
    exact (GraphNeighbourhoodSanity.isClosed_graphs X.hom S.hom (fun _ ↦ (x i).left)
      (by simp)).preimage (Scheme.Hom.continuous _)
  obtain ⟨t₀⟩ := (inferInstance : Nonempty S'.left)
  have hft (t : S'.left) : f t = f t₀ := PreconnectedSpace.constant inferInstance hc
  refine ⟨f t₀, fun t ↦ ⟨PUnit.unit, hft t ▸ hf t⟩, fun j hj ↦ ?_⟩
  exact hdis (hj t₀).choose_spec (hf t₀)

variable [Fintype ι]

/-- The point of `X ×_B S` with the coordinates `y` and `a`. -/
noncomputable abbrev pairPoint (a : S' ⟶ S) (y : S' ⟶ X) : S'.left ⟶ pullback X.hom S.hom :=
  pullback.lift y.left a.left (by simp)

omit [IsSeparated X.hom] [Fintype ι] in
theorem pairPoint_testMap : pairPoint (𝟙 S') y ≫ testMap a = pairPoint a y := by
  apply pullback.hom_ext <;> simp only [testMap, pullback.map, Category.assoc, pullback.lift_fst,
    pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id, Over.id_left, Category.id_comp]

/-- A point lies in the completion exactly when it maps to the union of the graphs as a set. -/
theorem graphsCompletion_iff_support :
    LiesInGraphs (fun i ↦ (x i).left) a.left y.left ↔
      ((graphsIdeal x).comap (pairPoint a y)).support = ⊤ := by
  rw [← graphsCompletion_baseChange x a y]
  refine (LanglandsTheory.GraphUnion.liesInGraphs_iff_range_subset _ y).trans ?_
  rw [← support_graphsIdeal, ← comap_graphsIdeal, ← pairPoint_testMap, IdealSheafData.comap_comp,
    IdealSheafData.support_comap _ (pairPoint _ _), Set.range_subset_iff]
  exact ⟨fun h ↦ TopologicalSpace.Closeds.ext (Set.eq_univ_of_forall h),
    fun h t ↦ (congrArg SetLike.coe h).ge (Set.mem_univ t)⟩

/-- **The completion is the union of the infinitesimal neighbourhoods of the graphs.** -/
theorem graphsCompletion_iff_neighbourhood [LocallyOfFiniteType X.hom] [IsAffine S'.left] :
    LiesInGraphs (fun i ↦ (x i).left) a.left y.left ↔
      ∃ (n : ℕ) (z : S'.left ⟶ (graphsNeighbourhood x).obj n),
        z ≫ (graphsIdeal x ^ (n + 1)).subschemeι = pairPoint a y := by
  set J := (graphsIdeal x).comap (pairPoint a y) with hJ
  have hfg : (J.ideal ⟨⊤, isAffineOpen_top _⟩).FG := by
    rw [hJ, ← pairPoint_testMap, IdealSheafData.comap_comp, comap_graphsIdeal]
    exact IdealSheafData.fg_ideal_comap _ (fg_graphsIdeal _) _
  rw [graphsCompletion_iff_support x a y]
  constructor
  · intro h
    have h₁ : J ≤ Scheme.nilradical _ := by
      rw [← IdealSheafData.vanishingIdeal_top, ← IdealSheafData.le_support_iff_le_vanishingIdeal, h]
    obtain ⟨n, hn⟩ := hfg.isNilpotent_iff_le_nilradical.2 (h₁ ⟨⊤, isAffineOpen_top _⟩)
    have h₂ : J ^ (n + 1) = ⊥ := IdealSheafData.ext_of_isAffine (by
      simp [pow_succ, hn])
    let I : (pullback X.hom S.hom).IdealSheafData := graphsIdeal x ^ (n + 1)
    have h₃ : I.subschemeι.ker ≤ (pairPoint a y).ker := by
      rw [IdealSheafData.ker_subschemeι, ← IdealSheafData.map_bot,
        IdealSheafData.le_map_iff_comap_le, IdealSheafData.comap_pow, ← hJ, h₂]
    let z : S'.left ⟶ I.subscheme := IsClosedImmersion.lift I.subschemeι _ h₃
    exact ⟨n, z, IsClosedImmersion.lift_fac _ _ h₃⟩
  · rintro ⟨n, z, hz⟩
    rw [IdealSheafData.support_comap, ← hz]
    refine TopologicalSpace.Closeds.ext (Set.eq_univ_of_forall fun t ↦ ?_)
    rw [← IdealSheafData.support_pow_succ _ n]
    exact (IdealSheafData.range_subschemeι (graphsIdeal x ^ (n + 1))).le ⟨z t, rfl⟩

omit [IsSeparated X.hom] in
/-- A power of the ideal of the union of the graphs lies in the product of their ideals. -/
theorem union_pow_le_graphsIdeal :
    (⨅ i, (pairPoint (𝟙 S) (x i)).ker) ^ Fintype.card ι ≤ graphsIdeal x := by
  classical
  suffices h : ∀ s : Finset ι, (⨅ i, (pairPoint (𝟙 S) (x i)).ker) ^ s.card ≤
      ∏ i ∈ s, (pairPoint (𝟙 S) (x i)).ker from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj, Finset.prod_insert hj, pow_succ']
    exact mul_le_mul' (iInf_le _ j) ih

/-- Over a reduced test scheme the completion consists of the points of the union of the graphs as a
closed subscheme. -/
theorem graphsCompletion_iff_union [IsReduced S'.left] :
    LiesInGraphs (fun i ↦ (x i).left) a.left y.left ↔
      ∃ z : S'.left ⟶ (⨅ i, (pairPoint (𝟙 S) (x i)).ker).subscheme,
        z ≫ (⨅ i, (pairPoint (𝟙 S) (x i)).ker).subschemeι = pairPoint a y := by
  set U := ⨅ i, (pairPoint (𝟙 S) (x i)).ker
  rw [graphsCompletion_iff_support x a y, IdealSheafData.support_eq_top_iff]
  trans U.comap (pairPoint a y) = ⊥
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h₁ : U.comap (pairPoint a y) ^ (Fintype.card ι + 1) = ⊥ := by
        refine le_bot_iff.1 (le_trans ?_ h.le)
        rw [← IdealSheafData.comap_pow]
        refine IdealSheafData.comap_mono _ (le_trans ?_ (union_pow_le_graphsIdeal x))
        exact pow_le_pow_right_of_le_one' le_top (Nat.le_succ _)
      rw [← IdealSheafData.support_eq_top_iff, ← IdealSheafData.support_pow_succ, h₁,
        IdealSheafData.support_bot]
    · exact le_bot_iff.1 ((IdealSheafData.comap_mono _ (le_iInf fun i ↦
        graphsIdeal_le_ker x i)).trans h.le)
  · rw [← le_bot_iff, ← IdealSheafData.le_map_iff_comap_le, IdealSheafData.map_bot]
    refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · have h₁ : U.subschemeι.ker ≤ (pairPoint a y).ker := by rwa [IdealSheafData.ker_subschemeι]
      exact ⟨IsClosedImmersion.lift U.subschemeι _ h₁, IsClosedImmersion.lift_fac _ _ h₁⟩
    · rw [← hz]
      exact (IdealSheafData.ker_subschemeι U).ge.trans (Scheme.Hom.le_ker_comp _ _)

end Completion

open Polynomial in
/-- Why the union of the graphs counts as a closed subset. On the affine line the polynomials over `R`
that vanish at two points `a` and `b` cut out the union of their graphs as a closed subscheme. A point
`c` of it can leave it under a change `φ` of the test ring after which the two points are equal. -/
theorem union_not_stable : ∃ (R R' : Type) (_ : CommRing R) (_ : CommRing R') (φ : R →+* R')
    (a b c : R), (∀ f : R[X], f.eval a = 0 → f.eval b = 0 → f.eval c = 0) ∧
      ∃ f : R'[X], f.eval (φ a) = 0 ∧ f.eval (φ b) = 0 ∧ f.eval (φ c) ≠ 0 := by
  refine ⟨TrivSqZeroExt ℚ (ℚ × ℚ), DualNumber ℚ, inferInstance, inferInstance,
    (TrivSqZeroExt.map (LinearMap.snd ℚ ℚ ℚ)).toRingHom, 0, .inr (1, 0), .inr (0, 1),
    fun f h₀ h₁ ↦ ?_, X, ?_, ?_, ?_⟩
  · have key (m : ℚ × ℚ) : f.eval (.inr m) = .inr ((f.derivative.eval 0).fst • m) := by
      have := f.eval_add_of_sq_eq_zero 0 (.inr m) (by rw [sq, TrivSqZeroExt.inr_mul_inr])
      rw [zero_add, h₀, zero_add] at this
      rw [this]
      ext <;> simp
    rw [key] at h₁ ⊢
    have h₂ := congrArg (fun r ↦ r.snd.1) h₁
    simp at h₂
    simp [h₂]
  · simp
  · simp
  · simpa using fun h ↦ one_ne_zero (congrArg TrivSqZeroExt.snd h)

section Line

variable {k : Type u} [CommRing k] {R R' : CommAlgCat.{u} k}

/-- On the affine line two families of points are disjoint exactly when every difference between a
coordinate of the one and one of the other is a unit; within a family points may coincide. -/
theorem disjointMarkedPoints_line (c : ι → R) (d : κ → R) :
    (∃ p : (disjointMarkedPoints (ClassicalLanglands.affineLine k) ι κ).obj
        (op ((algSpec (CommRingCat.of k)).obj (op R))),
      (disjointMarkedPointsι (ClassicalLanglands.affineLine k)).app _ p =
        Sum.elim (fun i ↦ linePoint (c i)) fun j ↦ linePoint (d j)) ↔
      ∀ i j, IsUnit (d j - c i) := by
  refine ⟨?_, fun h ↦ ⟨⟨(fun i ↦ linePoint (c i), fun j ↦ linePoint (d j)),
    fun j (t : PrimeSpectrum R) i ht ↦ ?_⟩, rfl⟩⟩
  · rintro ⟨p, hp⟩ i j
    have hc : p.1.1 i = linePoint (c i) := congrFun hp (.inl i)
    have hd : p.1.2 j = linePoint (d j) := congrFun hp (.inr j)
    by_contra hu
    obtain ⟨m, hm, hbm⟩ := exists_max_ideal_of_mem_nonunits hu
    have h := (fromSpecResidueField_linePoint_eq_iff ⟨m, hm.isPrime⟩ (c i) (d j)).2 hbm
    rw [← hc, ← hd] at h
    exact p.2 j (⟨m, hm.isPrime⟩ : PrimeSpectrum R) i (by rw [Category.id_comp]; exact h)
  · rw [Category.id_comp] at ht
    exact t.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
      ((fromSpecResidueField_linePoint_eq_iff t (c i) (d j)).1 ht) (h i j))

variable [Fintype ι]

/-- On the affine line over `k` the completion of the graphs of the points with coordinates `c i`
consists of the points whose coordinate `b` makes the product of the `b - c i` nilpotent: the points of
the formal completion of the line along the zeros of that product. -/
theorem graphsCompletion_line (φ : R ⟶ R') (c : ι → R) (b : R') :
    LiesInGraphs (fun i ↦ (linePoint (c i)).left)
        ((algSpec (CommRingCat.of k)).map φ.op).left (linePoint b).left ↔
      IsNilpotent (∏ i, (b - φ.hom (c i))) := by
  have h (i : ι) : (algSpec (CommRingCat.of k)).map φ.op ≫ linePoint (c i) =
      linePoint (φ.hom (c i)) := by
    refine ((algSpec (CommRingCat.of k)).map_comp _ _).symm.trans (congrArg _ ?_)
    refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext (Polynomial.algHom_ext ?_))
    simp
  refine (markedIncidence_fibre _ _ _).symm.trans ?_
  rw [← liesInGraphs_linePoint]
  simp only [h]
  exact ⟨by rintro ⟨⟨_, h⟩, rfl⟩; exact h, fun h ↦ ⟨⟨(_, linePoint b), h⟩, rfl⟩⟩

end Line

end ClassicalLanglands.MarkedPointsSanity
