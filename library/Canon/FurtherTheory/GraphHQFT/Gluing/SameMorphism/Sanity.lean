/-
Tests for the equivalence of coloured G-cobordisms.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Closed
import Canon.FurtherTheory.GraphHQFT.Gluing.SameMorphism
import Canon.Lemmas.FurtherTheory.GraphHQFT.CouponCylinder
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphIso
import Canon.Lemmas.FurtherTheory.GraphHQFT.LineTotal
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedTorus
import Canon.Lemmas.FurtherTheory.GraphHQFT.PlainIso
import Canon.Lemmas.FurtherTheory.GraphHQFT.StabiliseEnd
import Canon.Lemmas.FurtherTheory.GraphHQFT.Weight.ScalarCoupon
import Canon.Lemmas.HQFT.TwoCopies

/-!
# Tests for the equivalence of coloured `G`-cobordisms

* To represent the same morphism is an equivalence relation.
* Isomorphic graphs in closed manifolds represent the same morphism.  So do every cobordism and its
  stabilisations and conjugates, with the ends of the cobordism.
* The manifold with the identification of its boundary is an invariant.  So is the set of elements
  of `G` of the paths off the graph between two base points of the boundary.  This distinguishes
  cylinders with a coupon.
* Two colourings of one `G`-graph need not represent the same morphism.
* The identification of the colours of the ends counts too: cylinders with one arc, coloured by a
  line, represent the same morphism if and only if they have the same scalar.
* Cobordisms without graph represent the same morphism if and only if they are diffeomorphic with
  homotopic maps to `X`.  The cylinder over two copies of a surface and the one that exchanges them
  do not.
-/

namespace FurtherTheory.GraphHQFT.SameMorphismSanity

open Set CategoryTheory MonoidalCategory TensorCat TopologicalSpace HQFT ColouredCobordism
open DefectTQFT.SurfaceModel (torusX)
open scoped Manifold ContDiff

universe w w' v' v u

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

variable {M N : ColouredSurface S φ} {P Q : ColouredCobordism M N}

/-- To represent the same morphism is an equivalence relation. -/
theorem equivalence_sameMorphism (M N : ColouredSurface S φ) :
    Equivalence (ColouredCobordism.SameMorphism (M := M) (N := N)) :=
  Relation.EqvGen.is_equivalence _

/-- On an empty boundary there is nothing to keep. -/
theorem carriesEnds_of_isEmpty [IsEmpty M.M] [IsEmpty N.M] (P Q : ColouredCobordism M N) (j w) :
    P.CarriesEnds Q j w :=
  ⟨⟨isEmptyElim, fun {m} => isEmptyElim m.1.1⟩, isEmptyElim, fun {m} => isEmptyElim m.1.1⟩

/-- Isomorphic coloured graphs in closed manifolds represent the same morphism. -/
theorem sameMorphism_of_iso {P Q : ColouredXGraph S φ} (f : P.Iso Q) (hP hQ) :
    (P.toCobordism hP).SameMorphism (Q.toCobordism hQ) :=
  .isomorphism f (carriesEnds_of_isEmpty _ _ _ _)

/-- A coloured cobordism and its stabilisation represent the same morphism. -/
theorem sameMorphism_stabilise {Γ : RibbonGraph P.space} (J : P.graph.Insertion Γ)
    (h : Disjoint P.points Γ.support) : P.SameMorphism
      ⟨P.stabilise J h, P.source.stabilise J h, P.target.stabilise J h⟩ :=
  .stabilisation J h _ _ ⟨P.source.carries_stabilise J h, P.target.carries_stabilise J h⟩

/-- So do a coloured cobordism and its conjugate on a closed component that meets the graph. -/
theorem sameMorphism_conjugateOn (κ : G) {D : Clopens P.space.W}
    (hD : ∃ w ∈ P.graph.support, D = connectedComponent w)
    (h : Disjoint (D : Set P.space.W) ((𝓡∂ (2 + 1)).boundary P.space.W)) : P.SameMorphism
      ⟨P.conjugateOn κ D, P.source.conjugateOn κ h, P.target.conjugateOn κ h⟩ :=
  .conjugation κ D _ _ hD h ⟨P.source.carries_conjugateOn κ h, P.target.carries_conjugateOn κ h⟩

theorem ends_eq {j w} (h : P.CarriesEnds Q j w) : Q.ends = j ∘ P.ends :=
  funext fun
    | .inl m => h.1.1 m
    | .inr m => h.2.1 m

/-- The manifold, with its orientation and the identification of its boundary, is an invariant. -/
theorem exists_diffeomorph (h : P.SameMorphism Q) :
    ∃ f : P.space.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Q.space.W,
      P.space.orientation.IsPreserving Q.space.orientation f ∧ Q.ends = f ∘ P.ends := by
  induction h with
  | rel P Q h =>
    obtain ⟨f, h⟩ | ⟨_, J, _, s, t, rfl, h⟩ | ⟨κ, D, s, t, -, -, rfl, h⟩ := h
    · exact ⟨f.toDiffeomorph, f.isPreserving, ends_eq h⟩
    all_goals exact ⟨.refl _ _ _, ManifoldOrientation.isPreserving_id _, ends_eq h⟩
  | refl P => exact ⟨.refl _ _ _, ManifoldOrientation.isPreserving_id _, rfl⟩
  | symm _ _ _ ih =>
    obtain ⟨f, hf, h⟩ := ih
    exact ⟨f.symm, hf.symm (by simp) f, funext fun m => by simp [h]⟩
  | trans _ _ _ _ _ ih ih' =>
    obtain ⟨f, hf, h⟩ := ih
    obtain ⟨g, hg, h'⟩ := ih'
    exact ⟨f.trans g, hg.comp hf (g.mdifferentiable (by simp)) (f.mdifferentiable (by simp)),
      funext fun m => by simp [h, h']⟩

/-- So are the elements of `G` of the paths off the graph between base points of the boundary. -/
theorem elems_eq (h : P.SameMorphism Q) (m m' : M.M ⊕ N.M) :
    Q.elems φ (Q.ends m) (Q.ends m') = P.elems φ (P.ends m) (P.ends m') := by
  classical
  induction h with
  | rel P Q h =>
    obtain ⟨f, h⟩ | ⟨_, J, hJ, s, t, rfl, h⟩ | ⟨κ, D, s, t, -, hD, rfl, h⟩ := h <;>
      rw [ends_eq h]
    · exact f.elems_eq _ _
    · exact GGraph.elems_stabilise (φ := φ) J hJ _ _
    · exact (P.elems_conjugateOn κ D _ _).trans
        (if_neg fun h => disjoint_left.1 hD h (ends_mem_boundary m))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih'.trans ih

/-- **Non-example.**  Let the maps to `X` of two cylinders with a coupon run through loops along the
cylinder.  The cylinders do not represent the same morphism if the loops are not homotopic. -/
theorem not_sameMorphism_couponCylinder {p q : Path x x}
    (h : FundamentalGroup.Concat.mk p ≠ .mk q) :
    ¬ (couponCylinder p φ S).SameMorphism (couponCylinder q φ S) := fun H =>
  h (φ.injective (singleton_injective ((elems_couponGraph p φ).symm.trans
    ((elems_eq H (.inl (0 : Manifold.FlatTorus 2)) (.inr (0 : Manifold.FlatTorus 2))).symm.trans
      (elems_couponGraph q φ)))))

/-- **Non-example.**  The colours count: a coupon without arcs in the sphere that is coloured by `1`
and the same one coloured by `0` do not represent the same morphism. -/
theorem not_sameMorphism_scalarCoupon (h : 𝟙 (𝟙_ C) ≠ 0) :
    ¬ ((scalarCoupon S φ 1).toCobordism (boundary_scalarCoupon S φ 1)).SameMorphism
      ((scalarCoupon S φ 0).toCobordism (boundary_scalarCoupon S φ 0)) := fun H =>
  one_ne_zero ((Weight.total_isos_scalarCoupon_one S φ).symm.trans
    (((Weight.isos S φ).total_eq_of_sameMorphism H).trans
      (Weight.total_isos_scalarCoupon_zero S φ h)))

/-- **Values.**  The identification of the colours at the ends is kept.  Over a torus with one
marked point, coloured by a line, take the cylinder with one arc whose colour is identified with
that of the torus below by a scalar.  Two of these cylinders represent the same morphism if and only
if they have the same scalar. -/
theorem exists_sameMorphism_iff {A H : Type} [CommGroup A] [CommGroup H]
    (ψ : FundamentalGroup.Concat X x ≃* H) (a : A) : ∃ (i : ℝ × ℝ → (torusX PUnit.unit).M)
      (hi : IsThick _ univ (upright _ i)) (h : ∀ _, _), ∀ s t : ℚˣ,
        (strand hi h ψ a (.const _ x) (fun _ _ => rfl) s).SameMorphism
          (strand hi h ψ a (.const _ x) (fun _ _ => rfl) t) ↔ s = t := by
  obtain ⟨i, -, -, hi, h⟩ := exists_upright_torus PUnit.unit
  exact ⟨i, hi, h, fun s t => sameMorphism_strand_iff⟩

/-- Only cobordisms without graph represent the same morphism as one without graph. -/
theorem support_eq_empty_iff (h : P.SameMorphism Q) :
    P.graph.support = ∅ ↔ Q.graph.support = ∅ := by
  induction h with
  | rel P Q h =>
    obtain ⟨f, -⟩ | ⟨_, J, _, _, _, rfl, -⟩ | ⟨_, _, _, _, -, -, rfl, -⟩ := h
    · simp only [eq_empty_iff_forall_notMem]
      exact ⟨fun h w hw => h (f.toDiffeomorph.symm w) (f.mem_support_iff.1 (by simpa using hw)),
        fun h w hw => h _ (f.mem_support_iff.2 hw)⟩
    · have hr := P.graph.mem_support_iff.2
        ⟨.inl (J.arc J.below.1), _, P.graph.centre_mem_face _, rfl⟩
      exact ⟨fun h => (h.subset hr).elim, fun h => (h.subset (J.support_subset hr)).elim⟩
    · rfl
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **A cobordism without graph** represents the same morphism as another one if and only if some
isomorphism of `G`-graphs, that is a diffeomorphism that keeps the orientation, the base points and
the homotopy class of the map to `X`, keeps the identification of the boundary. -/
theorem sameMorphism_iff_exists_iso (hP : P.graph.support = ∅) :
    P.SameMorphism Q ↔
      ∃ f : P.toXGraph.Iso Q.toXGraph, Q.ends = f.toDiffeomorph ∘ P.ends := by
  constructor
  · intro h
    induction h with
    | rel P Q h =>
      obtain ⟨f, h⟩ | ⟨_, J, _, s, t, rfl, -⟩ | ⟨κ, D, s, t, ⟨w, hw, -⟩, -, rfl, -⟩ := h
      · exact ⟨f.toGraphIso, ends_eq h⟩
      · exact (hP.subset (P.graph.mem_support_iff.2
          ⟨.inl (J.arc J.below.1), _, P.graph.centre_mem_face _, rfl⟩)).elim
      · exact (hP.subset hw).elim
    | refl P => exact ⟨.refl _, rfl⟩
    | symm P Q h ih =>
      have hQ := (support_eq_empty_iff h).2 hP
      obtain ⟨f, hf⟩ := ih hQ
      obtain ⟨e, he⟩ := f.exists_symm hQ hP
      exact ⟨e, funext fun m => by simp [he, hf]⟩
    | trans P Q R h h' ih ih' =>
      have hQ := (support_eq_empty_iff h).1 hP
      obtain ⟨f, hf⟩ := ih hP
      obtain ⟨g, hg⟩ := ih' hQ
      obtain ⟨e, he⟩ := f.exists_trans g hP hQ ((support_eq_empty_iff h').1 hQ)
      exact ⟨e, funext fun m => by simp [he, hf, hg]⟩
  · rintro ⟨f, hf⟩
    have hr : IsEmpty (Fin P.graph.arcs) := (isEmpty_sum.1 (RibbonGraph.isEmpty_stratum hP)).1
    exact .isomorphism (.ofGraphIso f hP)
      ⟨⟨fun m => congrFun hf (.inl m), fun {_ a} => (hr.false (P.source.tip a).1).elim⟩,
        fun m => congrFun hf (.inr m), fun {_ a} => (hr.false (P.target.tip a).1).elim⟩

/-- **Non-example.**  The cylinder over two copies of a surface and the one that exchanges them do
not represent the same morphism. -/
theorem not_sameMorphism_exchange (M : XManifold.{0} X x 2) [Nonempty M.M] :
    ¬ ColouredCobordism.SameMorphism
      (.ofXCobordism S φ M.double.cylinderCobordism (.refl _) (.refl _))
      (.ofXCobordism S φ M.double.cylinderCobordism (.refl _) M.exchange) := by
  intro h
  obtain ⟨f, -, hf⟩ := exists_diffeomorph h
  inhabit M.M
  exact M.not_exchange f.continuous default (congrFun hf (.inl _)).symm (congrFun hf (.inr _)).symm

end FurtherTheory.GraphHQFT.SameMorphismSanity
