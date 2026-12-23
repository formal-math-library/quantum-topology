/-
Two round spheres as one world sheet, and the double of it.
-/
import Canon.DefectTQFT.FRS.GluingCobordism
import Canon.Lemmas.DefectTQFT.FRS.RoundCap

/-!
# Two round spheres

The round sphere cut along its equator and closed by two caps is two round spheres.  Here are the
world sheet with four bulk insertions at the poles of two spheres, its double of four spheres,
and the maps of the sphere and of the two caps into it.

## Main definitions

* `DefectTQFT.RoundSheets.compMap a`: the inclusion of the sphere `a`.
* `DefectTQFT.RoundSheets.spherePairs φ hφ`: two spheres with two bulk insertions each.
* `DefectTQFT.RoundSheets.pairsDouble φ hφ`: its double.
* `DefectTQFT.RoundSheets.restMap`: the sphere without equator as part of the two spheres.
* `DefectTQFT.RoundSheets.capMap b`: the projection of the cap `b` to the sphere `b`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory MonObj BordismB DGGPR Set AlgebraicTopology
open DefectTQFT.RoundSphere DefectTQFT.FRS

noncomputable section

universe w v u

namespace DefectTQFT.RoundSheets

/-- The inclusion of the first (`a = true`) or second sphere. -/
def compMap : Bool → Sheet → Sheet ⊕ Sheet
  | true => Sum.inl
  | false => Sum.inr

/-- The two spheres, oriented outwards. -/
def pairsOrientation : Manifold.Orientation (𝓡∂ 2) (Sheet ⊕ Sheet) :=
  sheetOrientation.sum sheetOrientation

theorem compMap_injective {a a' : Bool} {x x' : Sheet} (h : compMap a x = compMap a' x') :
    a = a' ∧ x = x' := by
  cases a <;> cases a' <;> simp [compMap] at h ⊢ <;> exact h

theorem contMDiff_compMap (a : Bool) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (compMap a) := by
  cases a
  · exact ContMDiff.inr
  · exact ContMDiff.inl

theorem mfderiv_compMap_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] (a : Bool) (g : N → Sheet) (x : N) (v : E) :
    (mfderiv I (𝓡∂ 2) (compMap a ∘ g) x v : EuclideanSpace ℝ (Fin 2)) =
      mfderiv I (𝓡∂ 2) g x v := by
  cases a
  · exact DFunLike.congr_fun (Manifold.mfderiv_inr_comp (M := Sheet) g x) v
  · exact DFunLike.congr_fun (Manifold.mfderiv_inl_comp (M' := Sheet) g x) v

theorem isPositivePair_compMap (a : Bool) {x : Sheet} {u v : EuclideanSpace ℝ (Fin 2)}
    (h : IsPositivePair sheetOrientation x u v) :
    IsPositivePair pairsOrientation (compMap a x) u v := by
  cases a <;> exact h

theorem preservesAt_compMap (a : Bool) (x : Sheet) :
    sheetOrientation.PreservesAt pairsOrientation (compMap a) x := by
  cases a
  · exact Manifold.Orientation.preserves_inr sheetOrientation sheetOrientation x
  · exact Manifold.Orientation.preserves_inl sheetOrientation sheetOrientation x

theorem mem_interior_pairs (y : Sheet ⊕ Sheet) : y ∈ (𝓡∂ 2).interior (Sheet ⊕ Sheet) := by
  rcases y with x | x
  · exact (𝓡∂ 2).interiorPoint_inl x BoundarylessManifold.isInteriorPoint
  · exact (𝓡∂ 2).interiorPoint_inr x BoundarylessManifold.isInteriorPoint

theorem notMem_boundary_pairs (y : Sheet ⊕ Sheet) : y ∉ (𝓡∂ 2).boundary (Sheet ⊕ Sheet) :=
  fun h => (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 2)).le_bot
    ⟨mem_interior_pairs y, h⟩

/-- A vector at a pole of one of the two spheres. -/
def pairVec (a b : Bool) (v : ℝ × ℝ × ℝ) :
    TangentSpace (𝓡∂ 2) (compMap a (toSheet (polePt b))) :=
  show EuclideanSpace ℝ (Fin 2) from sheetVec b v

/-- The four spheres over the two. -/
def pairsIncl : C((S2 ⊕ S2) ⊕ (S2 ⊕ S2), (Sheet ⊕ Sheet) × ℝ) where
  toFun := Sum.elim (fun s => (Sum.inl (incl s).1, (incl s).2))
    fun s => (Sum.inr (incl s).1, (incl s).2)
  continuous_toFun :=
    ((continuous_inl.comp (continuous_fst.comp incl.continuous)).prodMk
      (continuous_snd.comp incl.continuous)).sumElim
      ((continuous_inr.comp (continuous_fst.comp incl.continuous)).prodMk
        (continuous_snd.comp incl.continuous))

/-- The inclusion of the two spheres over the sphere `a`. -/
def compSpheres : Bool → S2 ⊕ S2 → (S2 ⊕ S2) ⊕ (S2 ⊕ S2)
  | true => Sum.inl
  | false => Sum.inr

theorem pairsIncl_compSpheres (a : Bool) (s : S2 ⊕ S2) :
    pairsIncl (compSpheres a s) = (compMap a (incl s).1, (incl s).2) := by
  cases a <;> rfl

theorem exists_compSpheres (y : (S2 ⊕ S2) ⊕ (S2 ⊕ S2)) : ∃ a s, compSpheres a s = y := by
  rcases y with s | s
  · exact ⟨true, s, rfl⟩
  · exact ⟨false, s, rfl⟩

theorem contMDiff_pairsIncl : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ pairsIncl :=
  ((ContMDiff.inl.comp (contMDiff_fst.comp contMDiff_incl)).prodMk
    (contMDiff_snd.comp contMDiff_incl)).sumElim
    ((ContMDiff.inr.comp (contMDiff_fst.comp contMDiff_incl)).prodMk
      (contMDiff_snd.comp contMDiff_incl))

theorem mfderiv_fst_pairsIncl (a : Bool) (s : S2 ⊕ S2) (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (pairsIncl y).1) (compSpheres a s) v :
        EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (incl y).1) s v := by
  cases a
  · exact (DFunLike.congr_fun (Manifold.mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓡∂ 2)
      (fun y => (pairsIncl y).1) s) v).symm.trans
      (mfderiv_compMap_comp false (fun y => (incl y).1) s v)
  · exact (DFunLike.congr_fun (Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡∂ 2)
      (fun y => (pairsIncl y).1) s) v).symm.trans
      (mfderiv_compMap_comp true (fun y => (incl y).1) s v)

theorem injective_mfderiv_pairsIncl (y : (S2 ⊕ S2) ⊕ (S2 ⊕ S2)) :
    Function.Injective (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) pairsIncl y) := by
  obtain ⟨a, s, rfl⟩ := exists_compSpheres y
  have hd := contMDiff_pairsIncl.mdifferentiable (by simp) (compSpheres a s)
  have hfst : Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (incl y).1) s) := by
    rcases s with p | p
    · rw [← Manifold.mfderiv_comp_inl]
      exact ((toSheet.isLocalDiffeomorph p).bijective_mfderiv (by simp)).1
    · rw [← Manifold.mfderiv_comp_inr]
      exact (((flip.trans toSheet).isLocalDiffeomorph p).bijective_mfderiv (by simp)).1
  intro v w h
  refine hfst ((mfderiv_fst_pairsIncl a s v).symm.trans (Eq.trans ?_ (mfderiv_fst_pairsIncl a s w)))
  rw [show (fun y => (pairsIncl y).1) = Prod.fst ∘ pairsIncl from rfl,
    mfderiv_comp (compSpheres a s) mdifferentiableAt_fst hd, mfderiv_fst]
  exact congrArg Prod.fst h

section Marks

variable {C : Type u}

/-- The point of the sphere `a` of a marked point of its double. -/
def compMark (a : Bool) (m : MarkedPoint C
      ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2))) :
    MarkedPoint C (((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).sum
      ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2))) :=
  if a then MarkedPoint.inl m else MarkedPoint.inr m

theorem compMark_spec (a : Bool) (m : MarkedPoint C
      ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2))) :
    (compMark a m).pt = compSpheres a m.pt ∧ (compMark a m).positive = m.positive ∧
      (compMark a m).colour = m.colour ∧
        ((compMark a m).vec : EuclideanSpace ℝ (Fin 2)) = m.vec := by
  cases a <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem mfderiv_compMark (a : Bool) (m : MarkedPoint C
      ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2))) :
    (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (pairsIncl y).1) (compMark a m).pt (compMark a m).vec :
        EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (incl y).1) m.pt m.vec := by
  cases a
  · exact mfderiv_fst_pairsIncl false m.pt m.vec
  · exact mfderiv_fst_pairsIncl true m.pt m.vec

end Marks

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {l r : Bool × Bool → C}

/-- Two round spheres with the bulk field `φ (a, b)` at the pole `b` of the sphere `a`, with the
germs of the two-point sheet. -/
def spherePairs (φ : ∀ c, (l c ⊗ A) ⊗ r c ⟶ A) (hφ : ∀ c, φ c ∈ bulkFields k A (l c) (r c)) :
    WorldSheet k A where
  carrier := Sheet ⊕ Sheet
  orientation := pairsOrientation
  Bulk := Bool × Bool
  bulkPt c := compMap c.1 (toSheet (polePt c.2))
  bulkPt_interior _ := mem_interior_pairs _
  bulkPt_injective := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h
    obtain ⟨h1, h2⟩ := compMap_injective h
    exact Prod.ext h1 (polePt_injective (toSheet.injective h2))
  bulkVec c := pairVec c.1 c.2 (-heightSign c.2, 0, 0)
  bulkVec_ne_zero c h := sheetVec_ne_zero (det3_germ c.2) h
  bulkLeft := l
  bulkRight := r
  bulkField := φ
  bulkField_mem := hφ
  Bdry := Empty
  bdryPt := Empty.elim
  bdryPt_boundary b := b.elim
  bdryPt_injective b := b.elim
  bdryVec b := b.elim
  bdryVec_ne_zero b := b.elim
  bdryVec_tangent b := b.elim
  bdryColour := Empty.elim
  bdrySource := Empty.elim
  bdryTarget := Empty.elim
  bdryField b := b.elim
  bdryField_mem b := b.elim
  segmentLabel x := absurd x.2.1 (notMem_boundary_pairs x.1)
  isLocallyConstant_segmentLabel := IsLocallyConstant.iff_eventually_eq _ |>.2 fun x =>
    absurd x.2.1 (notMem_boundary_pairs x.1)
  segmentLabel_near b := b.elim

/-- The four spheres with their points at the poles. -/
def pairsSurface (l r : Bool × Bool → C) : DecoratedSurface C :=
  (doubleSurface (fun b => l (true, b)) fun b => r (true, b)).sum
    (doubleSurface (fun b => l (false, b)) fun b => r (false, b))

instance : Subsingleton (singularCohomologyB ℝ ((S2 ⊕ S2) ⊕ (S2 ⊕ S2)) ℝ 1) :=
  ⟨fun a b => sub_eq_zero.1 (singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero
    ℝ ℝ 1 _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩

variable (φ : ∀ c, (l c ⊗ A) ⊗ r c ⟶ A) (hφ : ∀ c, φ c ∈ bulkFields k A (l c) (r c))

/-- The double of the sphere `a` alone. -/
abbrev compDouble (a : Bool) :
    Double (spherePair (fun b => φ (a, b)) fun b => hφ (a, b)) :=
  sphereDouble _ _

theorem mem_marks_pairsSurface {m : MarkedPoint C (((ClosedOrientedManifold.sphere 2).sum
      (ClosedOrientedManifold.sphere 2)).sum ((ClosedOrientedManifold.sphere 2).sum
      (ClosedOrientedManifold.sphere 2)))} (h : m ∈ (pairsSurface l r).marks) :
    ∃ a m', m' ∈ (compDouble φ hφ a).surface.marks ∧ compMark a m' = m := by
  rcases h with ⟨m', h', rfl⟩ | ⟨m', h', rfl⟩
  · exact ⟨true, m', h', rfl⟩
  · exact ⟨false, m', h', rfl⟩

theorem compMark_mem {a : Bool} {m : MarkedPoint C
      ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2))}
    (h : m ∈ (compDouble φ hφ a).surface.marks) : compMark a m ∈ (pairsSurface l r).marks := by
  cases a
  · exact Or.inr ⟨m, h, rfl⟩
  · exact Or.inl ⟨m, h, rfl⟩

/-- The double of the two spheres: four spheres. -/
def pairsDouble : Double (spherePairs φ hφ) where
  height _ := 1
  isBoundaryDefining :=
    { contMDiff := contMDiff_const
      nonneg := fun _ => zero_le_one
      eq_zero_iff := fun x => iff_of_false one_ne_zero (notMem_boundary_pairs x)
      mfderiv_ne_zero := fun x hx => absurd hx (notMem_boundary_pairs x) }
  surface := pairsSurface l r
  incl := pairsIncl
  contMDiff_incl := contMDiff_pairsIncl
  injective_incl := by
    intro y y' h
    obtain ⟨a, s, rfl⟩ := exists_compSpheres y
    obtain ⟨a', s', rfl⟩ := exists_compSpheres y'
    replace h : (compMap a (incl s).1, (incl s).2) = (compMap a' (incl s').1, (incl s').2) :=
      (pairsIncl_compSpheres a s).symm.trans (h.trans (pairsIncl_compSpheres a' s'))
    obtain ⟨rfl, h1⟩ := compMap_injective (congrArg Prod.fst h)
    exact congrArg _ ((compDouble φ hφ a).injective_incl (Prod.ext h1 (congrArg Prod.snd h :)))
  injective_mfderiv_incl := injective_mfderiv_pairsIncl
  range_incl := by
    ext ⟨y, t⟩
    constructor
    · rintro ⟨z, h⟩
      obtain ⟨a, s, rfl⟩ := exists_compSpheres z
      replace h : (compMap a (incl s).1, (incl s).2) = (y, t) :=
        (pairsIncl_compSpheres a s).symm.trans h
      have h' : incl s ∈ {p : Sheet × ℝ | p.2 ^ 2 = 1} :=
        (compDouble φ hφ a).range_incl ▸ mem_range_self s
      have e : (incl s).2 = t := congrArg Prod.snd h
      show t ^ 2 = 1
      rw [← e]
      exact h'
    · intro h
      obtain ⟨a, x, rfl⟩ : ∃ a x, compMap a x = y := by
        rcases y with x | x
        · exact ⟨true, x, rfl⟩
        · exact ⟨false, x, rfl⟩
      obtain ⟨s, hs⟩ : (x, t) ∈ range incl :=
        (compDouble φ hφ a).range_incl.symm ▸ (show t ^ 2 = 1 from h)
      exact ⟨compSpheres a s, (pairsIncl_compSpheres a s).trans
        (Prod.ext (congrArg (compMap a) (congrArg Prod.fst hs :)) (congrArg Prod.snd hs :))⟩
  upper_orientation := by
    rintro (s | s) h
    · exact (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ s).1
        ((Manifold.Orientation.preservesAt_inl_comp_iff _ _ _ _ s).2
          ((compDouble φ hφ true).upper_orientation s h))
    · exact (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ s).1
        ((Manifold.Orientation.preservesAt_inr_comp_iff _ _ _ _ s).2
          ((compDouble φ hφ false).upper_orientation s h))
  lower_orientation := by
    rintro (s | s) h
    all_goals
      rw [show -(spherePairs φ hφ).orientation = (-sheetOrientation).sum (-sheetOrientation) from
        Manifold.Orientation.neg_sum _ _]
    · exact (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ s).1
        ((Manifold.Orientation.preservesAt_inl_comp_iff _ _ _ _ s).2
          ((compDouble φ hφ true).lower_orientation s h))
    · exact (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ s).1
        ((Manifold.Orientation.preservesAt_inr_comp_iff _ _ _ _ s).2
          ((compDouble φ hφ false).lower_orientation s h))
  lagrangian_eq := by
    have h : Subsingleton (singularCohomologyB ℝ ((S2 ⊕ S2) ⊕ (S2 ⊕ S2)) ℝ 1) := inferInstance
    exact SetLike.ext fun a => iff_of_true ((h.elim a 0) ▸ zero_mem _) ((h.elim a 0) ▸ zero_mem _)
  marks_bulk c above := by
    obtain ⟨a, b⟩ := c
    obtain ⟨m, hm, hi, hp, hc, ho⟩ := (compDouble φ hφ a).marks_bulk b above
    obtain ⟨s1, s2, s3, -⟩ := compMark_spec a m
    refine ⟨compMark a m, compMark_mem φ hφ hm, ?_, s2.trans hp, s3.trans hc, ?_⟩
    · exact ((congrArg pairsIncl s1).trans (pairsIncl_compSpheres a m.pt)).trans (Prod.ext
        (congrArg (compMap a) (congrArg Prod.fst hi :)) (congrArg Prod.snd hi :))
    · have hd := mfderiv_compMark a m
      cases above <;> simp only [Bool.false_eq_true, if_true, if_false] at ho ⊢
      · exact isPositivePair_compMap a (hd ▸ ho)
      · exact isPositivePair_compMap a (hd ▸ ho)
  marks_bulk_opposite := by
    rintro ⟨a, b⟩ m hm m' hm' h1 h1' h2 h2'
    obtain ⟨a₁, m₁, hm₁, rfl⟩ := mem_marks_pairsSurface φ hφ hm
    obtain ⟨a₂, m₂, hm₂, rfl⟩ := mem_marks_pairsSurface φ hφ hm'
    have e : pairsIncl (compMark a₁ m₁).pt = (compMap a₁ (incl m₁.pt).1, (incl m₁.pt).2) :=
      (congrArg pairsIncl (compMark_spec a₁ m₁).1).trans (pairsIncl_compSpheres a₁ m₁.pt)
    have e' : pairsIncl (compMark a₂ m₂).pt = (compMap a₂ (incl m₂.pt).1, (incl m₂.pt).2) :=
      (congrArg pairsIncl (compMark_spec a₂ m₂).1).trans (pairsIncl_compSpheres a₂ m₂.pt)
    replace h1 : compMap a₁ (incl m₁.pt).1 = compMap a (toSheet (polePt b)) :=
      (congrArg Prod.fst e :).symm.trans h1
    replace h1' : compMap a₂ (incl m₂.pt).1 = compMap a (toSheet (polePt b)) :=
      (congrArg Prod.fst e' :).symm.trans h1'
    replace h2 : 0 < (incl m₁.pt).2 := lt_of_lt_of_eq h2 (congrArg Prod.snd e :)
    replace h2' : (incl m₂.pt).2 < 0 := lt_of_eq_of_lt (congrArg Prod.snd e' :).symm h2'
    obtain ⟨ha₁, k1⟩ := compMap_injective h1
    obtain ⟨ha₂, k2⟩ := compMap_injective h1'
    subst ha₁ ha₂
    obtain ⟨c, hc, he⟩ :=
      (compDouble φ hφ _).marks_bulk_opposite b m₁ hm₁ m₂ hm₂ k1 k2 h2 h2'
    refine ⟨c, hc, ?_⟩
    exact (mfderiv_compMark _ m₂).trans (he.trans
      (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => -c • z) (mfderiv_compMark _ m₁).symm))
  marks_bdry b := b.elim
  marks_over := by
    intro m hm
    obtain ⟨a, m', hm', rfl⟩ := mem_marks_pairsSurface φ hφ hm
    have e : pairsIncl (compMark a m').pt = (compMap a (incl m'.pt).1, (incl m'.pt).2) :=
      (congrArg pairsIncl (compMark_spec a m').1).trans (pairsIncl_compSpheres a m'.pt)
    rcases (compDouble φ hφ a).marks_over m' hm' with ⟨b, hb⟩ | ⟨b, -⟩
    · exact Or.inl ⟨(a, b), (congrArg (compMap a) hb).trans (congrArg Prod.fst e :).symm⟩
    · exact b.elim

/-- What is left of the sphere without equator, as part of the two spheres: the southern half on
the first, the northern on the second. -/
def restMap (x : Sheet) : Sheet ⊕ Sheet :=
  if (coord x).2.2 < 0 then Sum.inl x else Sum.inr x

/-- The projection of the cap `b` onto the sphere `b`. -/
def capMap (b : Bool) (p : ℝ × ℝ × ℝ) : Sheet ⊕ Sheet :=
  compMap b (spaceMap p)

theorem restMap_eq {x : Sheet} (hx : (coord x).2.2 ≠ 0) :
    ∃ b, heightSign b * (coord x).2.2 < 0 ∧ restMap x = compMap b x ∧
      restMap =ᶠ[𝓝 x] compMap b := by
  have hc : Continuous fun y => (coord y).2.2 :=
    (continuous_snd.comp continuous_snd).comp contMDiff_coord.continuous
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨true, by simpa [heightSign] using h, if_pos h, ?_⟩
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact if_pos hy
  · refine ⟨false, by simpa [heightSign] using h, if_neg h.not_gt, ?_⟩
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact if_neg (not_lt.2 hy.le)

theorem contMDiffAt_restMap {x : Sheet} (hx : (coord x).2.2 ≠ 0) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ restMap x := by
  obtain ⟨b, -, -, he⟩ := restMap_eq hx
  exact (contMDiff_compMap b x).congr_of_eventuallyEq he

theorem mfderiv_restMap {x : Sheet} (hx : (coord x).2.2 ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) restMap x v : EuclideanSpace ℝ (Fin 2)) = v := by
  obtain ⟨b, -, -, he⟩ := restMap_eq hx
  rw [he.mfderiv_eq]
  refine (mfderiv_compMap_comp (I := 𝓡∂ 2) b id x v).trans ?_
  rw [mfderiv_id]
  rfl

theorem preservesAt_restMap {x : Sheet} (hx : (coord x).2.2 ≠ 0) :
    sheetOrientation.PreservesAt pairsOrientation restMap x := by
  obtain ⟨b, -, hb, he⟩ := restMap_eq hx
  obtain ⟨L, hL, ho⟩ := preservesAt_compMap b x
  refine ⟨L, fun v => ?_, ?_⟩
  · rw [he.mfderiv_eq]
    exact hL v
  · refine ho.trans ?_
    rw [hb]

theorem contMDiffAt_capMap (b : Bool) {p : ℝ × ℝ × ℝ} (hp : 0 < sqLength p) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ (capMap b) p :=
  (contMDiff_compMap b _).comp p (contMDiffAt_spaceMap hp)

theorem mfderiv_capMap (b : Bool) (p v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (capMap b) p v : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) spaceMap p v :=
  mfderiv_compMap_comp b spaceMap p v

theorem isPositivePair_capMap (b : Bool) {p v w : ℝ × ℝ × ℝ} (hp : 0 < sqLength p)
    (h : 0 < RibbonGraphB.det3 p v w) :
    IsPositivePair pairsOrientation (capMap b p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (capMap b) p v)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (capMap b) p w) := by
  have := isPositivePair_compMap b (isPositivePair_spaceMap hp h)
  rwa [← mfderiv_capMap b, ← mfderiv_capMap b] at this

theorem capMap_injective {b b' : Bool} {p q : ℝ × ℝ × ℝ} (hp : sqLength p = 1)
    (hq : sqLength q = 1) (h : capMap b p = capMap b' q) : b = b' ∧ p = q :=
  ⟨(compMap_injective h).1, spaceMap_injOn hp hq (compMap_injective h).2⟩

theorem restMap_eq_capMap_iff {x : Sheet} (hx : (coord x).2.2 ≠ 0) {b : Bool} {p : ℝ × ℝ × ℝ}
    (hp : sqLength p = 1) :
    restMap x = capMap b p ↔ heightSign b * p.2.2 < 0 ∧ x = spaceMap p := by
  obtain ⟨b', hb', he, -⟩ := restMap_eq hx
  rw [he, capMap]
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ := compMap_injective h
    rw [coord_spaceMap hp] at hb'
    exact ⟨hb', rfl⟩
  · rintro ⟨h, rfl⟩
    rw [coord_spaceMap hp] at hb'
    have : b' = b := by
      cases b <;> cases b' <;> simp [heightSign] at h hb' ⊢ <;> linarith
    rw [this]

theorem restMap_injOn {x y : Sheet} (hx : (coord x).2.2 ≠ 0) (hy : (coord y).2.2 ≠ 0)
    (h : restMap x = restMap y) : x = y := by
  obtain ⟨a, -, ha, -⟩ := restMap_eq hx
  obtain ⟨a', -, ha', -⟩ := restMap_eq hy
  rw [ha, ha'] at h
  exact (compMap_injective h).2

theorem cover_pairs (y : Sheet ⊕ Sheet) :
    (∃ x : Sheet, (coord x).2.2 ≠ 0 ∧ restMap x = y) ∨
      ∃ b p, sqLength p = 1 ∧ 0 ≤ heightSign b * p.2.2 ∧ capMap b p = y := by
  have key : ∀ (b : Bool) (x : Sheet), compMap b x = y →
      (∃ x : Sheet, (coord x).2.2 ≠ 0 ∧ restMap x = y) ∨
        ∃ b p, sqLength p = 1 ∧ 0 ≤ heightSign b * p.2.2 ∧ capMap b p = y := fun b x h => by
    rcases le_or_gt 0 (heightSign b * (coord x).2.2) with h0 | h0
    · exact Or.inr ⟨b, coord x, sqLength_coord x, h0, by rw [capMap, spaceMap_coord, h]⟩
    · have hx : (coord x).2.2 ≠ 0 := fun e => by simp [e] at h0
      refine Or.inl ⟨x, hx, ?_⟩
      obtain ⟨b', hb', he, -⟩ := restMap_eq hx
      have : b' = b := by
        cases b <;> cases b' <;> simp [heightSign] at h0 hb' ⊢ <;> linarith
      rw [he, this, h]
  rcases y with x | x
  · exact key true x rfl
  · exact key false x rfl

theorem polePt_eq_ofSpace (b : Bool) : polePt b = ofSpace (0, 0, heightSign b) := by
  rw [polePt_eq, show ((0, 0, 2 * heightSign b) : ℝ × ℝ × ℝ) = (2 : ℝ) • (0, 0, heightSign b) by
    simp]
  exact ofSpace_smul two_pos (by cases b <;> norm_num [sqLength, heightSign])

theorem spaceMap_pole (b : Bool) : spaceMap (0, 0, heightSign b) = toSheet (polePt b) := by
  rw [spaceMap, polePt_eq_ofSpace]

/-- At a pole the projection has twice the differential of the polar cap. -/
theorem mfderiv_spaceMap_pole (b : Bool) (v : ℝ × ℝ × ℝ) :
    (sheetVec b v : EuclideanSpace ℝ (Fin 2)) =
      ((1 / 2 : ℝ) • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) spaceMap (0, 0, heightSign b) v :) := by
  have hp : 0 < sqLength (0, 0, heightSign b) := by cases b <;> norm_num [sqLength, heightSign]
  have hs : shifted b (0, 0, heightSign b) = (2 : ℝ) • ((0, 0, heightSign b) : ℝ × ℝ × ℝ) := by
    simp [shifted]
    ring
  have h1 := mfderiv_ofSpace_smul two_pos hp v
  rw [mfderiv_spaceMap hp, ← polePt_eq_ofSpace]
  unfold sheetVec poleVec
  have h2 : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (shifted b (0, 0, heightSign b)) v :
      EuclideanSpace ℝ (Fin 2)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace ((2 : ℝ) • (0, 0, heightSign b)) v :=
    congrArg (fun q => (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace q v : EuclideanSpace ℝ (Fin 2))) hs
  generalize (mfderiv (𝓡 2) (𝓡∂ 2) toSheet (polePt b) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) = T
  refine (congrArg T h2).trans (Eq.trans ?_
    (congrArg (fun z => (1 / 2 : ℝ) • T z) h1).symm)
  refine Eq.trans ?_ (congrArg ((1 / 2 : ℝ) • ·) (map_smul T (2 : ℝ) _)).symm
  rw [smul_smul]
  norm_num

end DefectTQFT.RoundSheets

end
