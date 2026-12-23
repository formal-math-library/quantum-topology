import Canon.DerivedGeometry.NegatedSheaves.Sanity
import Canon.LanglandsStatement.HalfTwist
import Canon.LanglandsStatement.SquareRootGerbe.Sanity
import Canon.LanglandsStatement.StackLine.Operations
import Canon.Lemmas.DerivedGeometry.SelfNegatedSheaves
import Canon.Lemmas.DerivedGeometry.ZeroSheafNegated
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint.NotZero
import Canon.Lemmas.FurtherTheory.SheafColimits.Sheaves
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.LanglandsSpectral.TORI.DetLineTorus
import Canon.Lemmas.LanglandsStatement.DetLine.Existence
import Canon.Lemmas.LanglandsStatement.DetLine.Unique
import Canon.Lemmas.LanglandsStatement.HalfTwist.Untwist
import Canon.Lemmas.LanglandsStatement.StackLine.GerbeMaps
import Canon.Lemmas.MainEquivalence.LeviTwist.LineIsos
import Canon.Lemmas.MainEquivalence.Lines.TensorLines

/-!
# Tests of half-twisted D-modules

The determinant line on the stack of bundles on a curve has half-twisted D-modules, the same for
each choice of that line.  A square root of a line identifies its half-twisted D-modules with the
D-modules on the prestack, so some are not zero.  For a torus the determinant line has a square
root.

The automorphism `-1` acts on half-twisted D-modules as minus the identity and on those that come
from the prestack as the identity: the structure sheaf is not half-twisted.  Along the trivial root
of the trivial line a half-twisted sheaf pulls back to a sheaf twisted for the group of signs.
-/

noncomputable section

namespace LanglandsStatement.HalfTwistSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open DerivedGeometry InfinityCat
open ClassicalPrestack (deRhamMap dmodPullback)

section Loops

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : ClassicalPrestack k} (L : StackLine X)

omit [Algebra ℚ k] in
/-- The algebras along the edge of `-1` at a point are constant. -/
theorem pointsProjection_gerbeNeg (p : ((squareRootGerbe L).points) _⦋0⦌) :
    (squareRootGerbe L).pointsProjection.app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((gerbeNeg L).hom.app (ComposableArrows.obj' p 0))) =
      (nerve (CommAlgCat.{u} k)).σ 0 ((squareRootGerbe L).pointsProjection.app (op ⦋0⦌) p) := by
  have hp : p = ComposableArrows.mk₀ (ComposableArrows.obj' p 0) := ComposableArrows.ext₀ rfl
  generalize ComposableArrows.obj' p 0 = P at hp ⊢
  subst hp
  have h0 : (squareRootGerbe L).pointsProjection.app (op ⦋0⦌) (ComposableArrows.mk₀ P) =
      ComposableArrows.mk₀ (X.p.obj P.point) := ComposableArrows.ext₀ rfl
  rw [h0, nerve.σ₀_mk₀_eq]
  refine ComposableArrows.ext₁ rfl rfl ?_
  change X.p.map (𝟙 P.point) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
  simp

omit [Algebra ℚ k] in
/-- At every dg point of the de Rham prestack of the gerbe there is a loop of `-1`. -/
theorem exists_mem_negLoops
    {y : (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌} :
    ∃ e ∈ negLoops L, (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}).δ 1 e = y ∧
      (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}).δ 0 e = y := by
  obtain ⟨⟨⟨⟨p, a⟩, hpa⟩, R⟩, hy⟩ := y
  let P : (squareRootGerbe L).obj := ComposableArrows.obj' p 0
  have hpa' : (squareRootGerbe L).pointsProjection.app (op ⦋0⦌) p =
      (animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) a := hpa
  have h2 := congrArg ((nerve (CommAlgCat.{u} k)).σ 0) hpa'
  have h3 := (NatTrans.naturality_apply (animatedAlgebras.reducedPiZero k)
    (SimplexCategory.σ (0 : Fin 1)).op a).symm
  have he := ((pointsProjection_gerbeNeg L p).trans h2).trans h3
  let e : (ClassicalPrestack.deRham (squareRootGerbe L)).points _⦋1⦌ :=
    ⟨(_, (animatedAlgebras k).σ 0 a), he⟩
  have hy' : (a : (animatedAlgebras k) _⦋0⦌) = (toAnimated k).app (op ⦋0⦌) R := hy
  have h4 := congrArg ((animatedAlgebras k).σ 0) hy'
  have h5 := (NatTrans.naturality_apply (toAnimated k) (SimplexCategory.σ (0 : Fin 1)).op R).symm
  have he' := h4.trans h5
  refine ⟨⟨(e, (DGAlgebra k).σ 0 R), he'⟩, ⟨P, a, R, rfl, rfl⟩, ?_, ?_⟩
  · refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_)
    · exact ComposableArrows.ext₀ rfl
    · exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) a
    · exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) R
  · refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_)
    · exact ComposableArrows.ext₀ rfl
    · exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) a
    · exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) R

/-- The map of dg points to the de Rham prestack of the base. -/
abbrev projection : (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) ⟶
    Prestack.dgPoints X.deRham :=
  Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (squareRootGerbeProj L))

omit [Algebra ℚ k] in
/-- Over a loop of `-1` the map of roots is negation. -/
theorem root_negLoop {e : (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋1⦌}
    (he : e ∈ negLoops L) :
    ∃ (P : (squareRootGerbe L).obj) (f : P ⟶ P),
      e.1.1.1.1 = ComposableArrows.mk₁ f ∧ ∀ z, f.root z = -z := by
  obtain ⟨P, a, R, h, -⟩ := he
  exact ⟨P, _, congrArg Prod.fst h, fun _ => rfl⟩

omit [Algebra ℚ k] in
/-- The loops of `-1` become constant on the base. -/
theorem projection_negLoop {e : (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋1⦌}
    (he : e ∈ negLoops L) :
    (projection L).app _ e = (Prestack.dgPoints X.deRham : SSet.{u + 1}).σ 0 ((projection L).app _
      ((Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}).δ 1 e)) := by
  obtain ⟨P, a, R, h1, h2⟩ := he
  obtain ⟨⟨⟨⟨p, b⟩, hpb⟩, S⟩, hS⟩ := e
  obtain ⟨rfl, rfl⟩ : p = ComposableArrows.mk₁ ((gerbeNeg L).hom.app P) ∧
      b = (animatedAlgebras k).σ 0 a := Prod.ext_iff.1 h1
  obtain rfl : S = (DGAlgebra k).σ 0 R := h2
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_)
  · exact ComposableArrows.ext₁ rfl rfl (by
      change 𝟙 P.point = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      simp)
  · exact (congrArg ((animatedAlgebras k).σ 0) (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) a)).symm
  · exact (congrArg ((DGAlgebra k).σ 0) (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) R)).symm

/-- A sheaf pulled back from the base is not half-twisted once its value at some point of the gerbe
over the ground ring is the ground ring: `-1` fixes it. -/
theorem pullback_not_mem [Nontrivial k]
    (F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
    (s : (Prestack.dgPoints X.deRham : SSet.{u + 1}) ⟶ moduleFamily k)
    (hF : Prestack.sectionMap _ F = projection L ≫ s)
    (y : (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
    (hy : (Prestack.sectionMap _ F).app _ y =
      (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌)
        (ComposableArrows.mk₀
          (show (moduleTuples k).Obj from NegatedSheavesSanity.unitTuple k))) :
    F ∉ (halfTwisted L).obj (op ⦋0⦌) := by
  intro h
  obtain ⟨e, he, he1, -⟩ := exists_mem_negLoops L (y := y)
  obtain ⟨σ, -, h2, h1, h0⟩ := (vertex_mem_fullSubcomplex_iff _).1 h e he
  rw [he1, hy] at h1 h0
  have hdeg := (SSet.σ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) (0 : Fin 1)
      (ComposableArrows.mk₀
        (show (moduleTuples k).Obj from NegatedSheavesSanity.unitTuple k))).symm.trans
    (congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)) (nerve.σ₀_mk₀_eq _))
  refine NegatedSheavesSanity.not_exists_homotopy_negEdge_id (k := k) ⟨σ, ?_, h1, ?_⟩
  · refine h0.trans ?_
    exact hdeg
  · refine h2.trans ?_
    rw [hF, NatTrans.comp_app_apply, projection_negLoop L he, he1, SSet.σ_naturality_apply,
      ← NatTrans.comp_app_apply, ← hF, hy]
    exact hdeg

omit [Algebra ℚ k] in
variable (k) in
/-- Over the final prestack the gerbe of the trivial line has a point over the ground ring. -/
theorem exists_groundPoint : ∃ y, (Prestack.dgPoints.algebra
    (squareRootGerbe (StackLine.trivial (ClassicalPrestack.base k))).deRham).app (op ⦋0⦌) y =
      groundVertex k := by
  let a : (animatedAlgebras k) _⦋0⦌ := (toAnimated k).app _ (groundVertex k)
  let A : CommAlgCat.{u} k :=
    ComposableArrows.obj' ((animatedAlgebras.reducedPiZero k).app _ a) 0
  obtain ⟨P, hP, -⟩ := SquareRootGerbeSanity.exists_trivial_root
    (X := ClassicalPrestack.base k) A
  let q : (squareRootGerbe (StackLine.trivial (ClassicalPrestack.base k))).deRham.points _⦋0⦌ :=
    ⟨(ComposableArrows.mk₀ P, a), ComposableArrows.ext₀ hP⟩
  exact ⟨⟨(q, groundVertex k), rfl⟩, rfl⟩

omit [Algebra ℚ k] in
/-- Over the final prestack the gerbe of the trivial line has a loop of `-1`: its half-twisted
sheaves carry a condition. -/
theorem negLoops_nonempty :
    (negLoops (StackLine.trivial (ClassicalPrestack.base k))).Nonempty := by
  obtain ⟨y, -⟩ := exists_groundPoint k
  obtain ⟨e, he, -⟩ := exists_mem_negLoops (StackLine.trivial (ClassicalPrestack.base k)) (y := y)
  exact ⟨e, he⟩

/-- The structure sheaf of the gerbe of the trivial line is not half-twisted. -/
theorem structureSheaf_notMem [Nontrivial k] :
    Prestack.structureSheaf
        (squareRootGerbe (StackLine.trivial (ClassicalPrestack.base k))).deRham ∉
      (halfTwisted (StackLine.trivial (ClassicalPrestack.base k))).obj (op ⦋0⦌) := by
  obtain ⟨y, hy⟩ := exists_groundPoint k
  have h := (homVertexEquiv _ _).symm_apply_apply (Prestack.dgPoints.algebra
    (squareRootGerbe (StackLine.trivial (ClassicalPrestack.base k))).deRham ≫ unitSection k)
  refine pullback_not_mem (StackLine.trivial (ClassicalPrestack.base k)) _
    (Prestack.dgPoints.algebra (ClassicalPrestack.base k).deRham ≫ unitSection k) (h.trans ?_) y ?_
  · rw [← Category.assoc, Prestack.dgPointsMap_algebra]
  · refine (congrArg (fun s => s.app (op ⦋0⦌) y) h).trans
      ((congrArg ((unitSection k).app _) hy).trans ?_)
    exact Prestack.moduleFamily_vertex_eq _

section Functoriality

variable {Y : ClassicalPrestack k} {L' : StackLine Y}
  (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) (e : StackLine.Iso L' (L.pullback F))

omit [Algebra ℚ k] in
/-- A map of gerbes of square roots carries `-1` to `-1`. -/
theorem map_gerbeNeg (P : (squareRootGerbe L').obj) :
    (squareRootGerbeMap F e).map ((gerbeNeg L').hom.app P) =
      (gerbeNeg L).hom.app ((squareRootGerbeMap F e).obj P) :=
  SquareRootPoint.Hom.ext (F.map_id _) rfl

omit [Algebra ℚ k] in
/-- A map of gerbes of square roots carries loops of `-1` to loops of `-1`. -/
theorem map_mem_negLoops
    {ε : (Prestack.dgPoints (squareRootGerbe L').deRham : SSet.{u + 1}) _⦋1⦌}
    (hε : ε ∈ negLoops L') :
    (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (squareRootGerbeMap F e))).app _ ε ∈
      negLoops L := by
  obtain ⟨P, a, R, h1, h2⟩ := hε
  refine ⟨(squareRootGerbeMap F e).obj P, a, R, ?_, h2⟩
  obtain ⟨⟨⟨⟨p, b⟩, hpb⟩, S⟩, hS⟩ := ε
  obtain ⟨rfl, rfl⟩ : p = ComposableArrows.mk₁ ((gerbeNeg L').hom.app P) ∧
      b = (animatedAlgebras k).σ 0 a := Prod.ext_iff.1 h1
  refine Prod.ext ?_ rfl
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (squareRootGerbeMap F e).map ((gerbeNeg L').hom.app P) =
    𝟙 _ ≫ (gerbeNeg L).hom.app ((squareRootGerbeMap F e).obj P) ≫ 𝟙 _
  simp [map_gerbeNeg]

/-- Pullback along a map of gerbes of square roots keeps half-twisted sheaves half-twisted. -/
theorem pullback_mem_halfTwisted
    (A : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
    (B : (Prestack.QCoh (squareRootGerbe L').deRham : SSet.{u + 1}) _⦋0⦌)
    (hB : B.1 = (Prestack.pullback
      (ClassicalPrestack.deRhamMap (squareRootGerbeMap F e))).app _ A.1)
    (hA : A ∈ (halfTwisted L).obj (op ⦋0⦌)) : B ∈ (halfTwisted L').obj (op ⦋0⦌) := by
  refine (vertex_mem_fullSubcomplex_iff _).2 fun ε hε => ?_
  obtain ⟨σ, h3, h2, h1, h0⟩ :=
    (vertex_mem_fullSubcomplex_iff _).1 hA _ (map_mem_negLoops L F e hε)
  have hs : Prestack.sectionMap _ B =
      Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (squareRootGerbeMap F e)) ≫
        Prestack.sectionMap _ A := by
    unfold Prestack.sectionMap
    rw [hB]
    rfl
  refine ⟨σ, h3, ?_, ?_, ?_⟩ <;> rw [hs]
  exacts [h2, h1, h0]

end Functoriality

/-- The zero sheaf is half-twisted, for every line. -/
theorem zeroSheaf_mem_halfTwisted :
    Prestack.zeroSheaf (squareRootGerbe L).deRham ∈ (halfTwisted L).obj (op ⦋0⦌) :=
  (vertex_mem_fullSubcomplex_iff _).2 fun e he => by
    obtain ⟨-, -, R, -, hR⟩ := he
    exact Prestack.isNegatedBy_zeroSheaf e R hR

section Signs

open NegatedSheavesSanity (signPrestack sign sign_id sign_comp sign_eq_one_or IsSignLoop placeSign)

omit [Algebra ℚ k] in
/-- A map of algebras times a sign spans the target and respects products up to that sign. -/
theorem signed_algHom {A B : CommAlgCat.{u} k} (φ : A ⟶ B) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (∀ r x : A, s • φ.hom (r * x) = φ.hom r * (s • φ.hom x)) ∧
      Submodule.span B (Set.range fun x : A => s • φ.hom x) = ⊤ ∧
      ∀ x y : A, φ.hom (x * y) = (s • φ.hom x) * (s • φ.hom y) := by
  refine ⟨fun r x => by rw [map_mul, mul_smul_comm], Submodule.eq_top_iff'.2 fun y => ?_,
    fun x y => by rcases hs with rfl | rfl <;> simp⟩
  have h : y = (s • y) • (s • (1 : B)) := by rcases hs with rfl | rfl <;> simp
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, congrArg (s • ·) (map_one φ.hom)⟩)

variable (k) in
/-- The trivial root of the trivial line, with the signs acting by scalars. -/
def trivialRoot : (signPrestack k).toBasedCategory ⥤ᵇ
    (squareRootGerbe (StackLine.trivial (ClassicalPrestack.base k))).toBasedCategory where
  obj a :=
    { point := a.base
      root := ModuleCat.of _ ((ClassicalPrestack.base k).p.obj a.base)
      invertible :=
        inferInstanceAs (Module.Invertible _ ((ClassicalPrestack.base k).p.obj a.base))
      square := LinearMap.mul _ _
      square_surjective := fun y => ⟨(1 : (ClassicalPrestack.base k).p.obj a.base) ⊗ₜ y,
        one_mul (M := (ClassicalPrestack.base k).p.obj a.base) y⟩ }
  map {a b} f :=
    { point := f.base
      root := sign f • f.base.hom.toRingHom.toAddMonoidHom
      root_smul := (signed_algHom f.base (sign_eq_one_or f)).1
      span_range_root := (signed_algHom f.base (sign_eq_one_or f)).2.1
      map_square := (signed_algHom f.base (sign_eq_one_or f)).2.2 }
  map_id a := SquareRootPoint.Hom.ext rfl (AddMonoidHom.ext fun x => one_zsmul x)
  map_comp {a b c} f g := SquareRootPoint.Hom.ext rfl (AddMonoidHom.ext fun x => by
    change sign (f ≫ g) • g.base.hom (f.base.hom x) =
      sign g • g.base.hom (sign f • f.base.hom x)
    rw [map_zsmul, smul_smul, sign_comp, mul_comm])
  w := rfl

omit [Algebra ℚ k] in
/-- The trivial root carries a loop of sign `-1` to a loop of `-1`. -/
theorem map_mem_negLoops_trivialRoot
    {ε : (Prestack.dgPoints (signPrestack k).deRham : SSet.{u + 1}) _⦋1⦌} (hε : IsSignLoop ε) :
    (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (trivialRoot k))).app _ ε ∈
      negLoops (StackLine.trivial (ClassicalPrestack.base k)) := by
  obtain ⟨⟨⟨⟨g, b⟩, hgb⟩, S⟩, hS⟩ := ε
  obtain ⟨hs, R, hR⟩ := hε
  obtain rfl : S = (DGAlgebra k).σ 0 (algebraVertex R) := hR
  let a := (toAnimated k).app (op ⦋0⦌) (algebraVertex R)
  have hb : b = (animatedAlgebras k).σ 0 a :=
    Eq.trans hS (SSet.σ_naturality_apply (toAnimated k) (0 : Fin 1) _)
  subst hb
  have hg : (signPrestack k).pointsProjection.app (op ⦋1⦌) g =
      (nerve (CommAlgCat.{u} k)).σ 0 ((animatedAlgebras.reducedPiZero k).app _ a) :=
    Eq.trans hgb (SSet.σ_naturality_apply (animatedAlgebras.reducedPiZero k) (0 : Fin 1) a)
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective g
  replace hs : sign f = -1 := by
    change placeSign (ComposableArrows.mk₁ f) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ = -1 at hs
    unfold placeSign at hs
    rw [dif_pos (Fin.zero_le (1 : Fin 2))] at hs
    exact hs
  refine ⟨(trivialRoot k).obj x, a, algebraVertex R, Prod.ext ?_ rfl, rfl⟩
  have h0 : y = x := by
    have h1 := congrArg (fun c : ComposableArrows (CommAlgCat.{u} k) 1 => c.obj 0) hg
    have h2 := congrArg (fun c : ComposableArrows (CommAlgCat.{u} k) 1 => c.obj 1) hg
    obtain ⟨xb, xp⟩ := x
    obtain ⟨yb, yp⟩ := y
    obtain rfl : yb = xb := h2.trans h1.symm
    rfl
  subst h0
  have hbase : f.base = 𝟙 _ := by
    let A : ComposableArrows (CommAlgCat.{u} k) 0 :=
      (animatedAlgebras.reducedPiZero k).app _ a
    have hA : (nerve (CommAlgCat.{u} k)).σ 0 A = ComposableArrows.mk₁ (𝟙 (A.obj 0)) :=
      (congrArg ((nerve (CommAlgCat.{u} k)).σ 0)
        (ComposableArrows.ext₀ rfl : A = ComposableArrows.mk₀ (A.obj 0))).trans
          (nerve.σ₀_mk₀_eq _)
    have h := Functor.congr_hom (hg.trans hA) (homOfLE (Fin.zero_le (1 : Fin 2)))
    exact h.trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
      ((eqToHom_trans _ _).trans (eqToHom_refl _ _)))
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ (((Category.id_comp _).trans (Category.comp_id _)).symm)
  refine SquareRootPoint.Hom.ext hbase (AddMonoidHom.ext fun z => ?_)
  change sign f • f.base.hom z = -z
  rw [hs, hbase]
  exact neg_one_zsmul z

/-- A half-twisted sheaf pulls back along the trivial root to a sheaf that the loops of sign `-1`
negate, so to a twisted sheaf for the group of signs. -/
theorem pullback_trivialRoot_mem
    (A : (Prestack.QCoh (squareRootGerbe (StackLine.trivial (ClassicalPrestack.base k))).deRham :
      SSet.{u + 1}) _⦋0⦌)
    (B : (Prestack.QCoh (signPrestack k).deRham : SSet.{u + 1}) _⦋0⦌)
    (hB : B.1 = (Prestack.pullback
      (ClassicalPrestack.deRhamMap (trivialRoot k))).app _ A.1)
    (hA : A ∈ (halfTwisted (StackLine.trivial (ClassicalPrestack.base k))).obj (op ⦋0⦌)) :
    B ∈ (Prestack.negatedSheaves (signPrestack k).deRham {e | IsSignLoop e}).obj (op ⦋0⦌) := by
  refine (vertex_mem_fullSubcomplex_iff _).2 fun ε hε => ?_
  obtain ⟨σ, h3, h2, h1, h0⟩ :=
    (vertex_mem_fullSubcomplex_iff _).1 hA _ (map_mem_negLoops_trivialRoot hε)
  have hs : Prestack.sectionMap _ B =
      Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (trivialRoot k)) ≫
        Prestack.sectionMap _ A := by
    unfold Prestack.sectionMap
    rw [hB]
    rfl
  refine ⟨σ, h3, ?_, ?_, ?_⟩ <;> rw [hs]
  exacts [h2, h1, h0]

end Signs

end Loops

section Action

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} (L : StackLine X)

/-- The D-modules on the gerbe on which `-1` acts as minus the identity are the half-twisted ones,
and on those that come from the prestack it acts as the identity. -/
theorem mem_halfTwisted_iff
    [Preadditive (hoFunctor.obj (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}))] :
    (∀ F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌,
      F ∈ (halfTwisted L).obj (op ⦋0⦌) ↔ involutionClass L F = -𝟙 _) ∧
      ∀ N : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌,
        involutionClass L ((dmodPullback (squareRootGerbeProj L)).app _ N) = 𝟙 _ := by
  have := (StableSheaves.isStableCategory_qcoh X.deRham).quasicategory
  refine ⟨mem_halfTwisted_iff_involution L, fun N => ?_⟩
  have h₁ : (hoFunctor.map (dmodPullback (squareRootGerbeProj L))).toFunctor.map
      ((X.hoCentre 1).app (SSet.hoObj N)) = involutionClass L _ :=
    (Truncated.mapHomotopyCategory_homMk _ _).trans
      (congrArg Truncated.HomotopyCategory.homMk (Truncated.Edge.ext
        (LanglandsSpectral.underlyingPullback_actEdge (squareRootGerbeProj L) (gerbeCentre L) 1
          (fun _ => rfl) N)))
  have h₂ : (X.hoCentre 1).app (SSet.hoObj N) = 𝟙 _ := by rw [map_one]; rfl
  exact h₁.symm.trans ((congrArg _ h₂).trans (CategoryTheory.Functor.map_id _ _))

/-- A half-twisted D-module that comes from the prestack is zero. -/
theorem isZeroVertex_of_pullback_mem (N : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)
    (h : (dmodPullback (squareRootGerbeProj L)).app _ N ∈ (halfTwisted L).obj (op ⦋0⦌)) :
    IsZeroVertex (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1})
      ((dmodPullback (squareRootGerbeProj L)).app _ N) := by
  refine Prestack.isZeroVertex_of_isNegationEdge fun y => ?_
  obtain ⟨e, he, rfl, -⟩ := exists_mem_negLoops L (y := y)
  have h₁ := (vertex_mem_fullSubcomplex_iff _).1 h e he
  have h₂ : (Prestack.sectionMap _ ((dmodPullback (squareRootGerbeProj L)).app _ N)).app _ e =
      (moduleFamily k).σ 0 ((Prestack.sectionMap _
        ((dmodPullback (squareRootGerbeProj L)).app _ N)).app _
          ((Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}).δ 1 e)) :=
    (congrArg ((Prestack.sectionMap _ N).app (op ⦋1⦌)) (projection_negLoop L he)).trans
      (SSet.σ_naturality_apply _ _ _)
  exact h₂ ▸ h₁

open MainEquivalence.LeviTwist in
/-- A square root of the line identifies its half-twisted D-modules with the D-modules on the
prestack, by inverse image along a section of the gerbe. -/
theorem exists_section_isEquivalence {L R : StackLine X} (i : StackLine.Iso (R.tensor R) L) :
    ∃ s : X.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory,
      s.comp (squareRootGerbeProj L) = BasedFunctor.id _ ∧
        InfinityCat.IsEquivalence ((halfTwisted L).ι ≫ dmodPullback s) := by
  let T := StackLine.trivial X
  let e : StackLine.Iso T T := ⟨fun _ => .refl _ _, fun _ _ => rfl⟩
  let j : StackLine.Iso (T.tensor (R.tensor R)) (L.pullback (BasedFunctor.id X.toBasedCategory)) :=
    (StackLine.trivialTensorIso (R.tensor R)).trans (i.trans (.ofId L))
  let Φ := rootTwistAlong (BasedFunctor.id X.toBasedCategory) j
  obtain ⟨E, hE, hE'⟩ := exists_isEquivalence_halfTwisted
    (rootTwistAlong_map_negHom (BasedFunctor.id X.toBasedCategory) j)
    ((isPointEquivalence_rootTwist T R).comp (isPointEquivalence_squareRootGerbeMap_id j))
  refine ⟨(sqrtSection e).comp Φ, rfl, ?_⟩
  have h : (halfTwisted L).ι ≫ dmodPullback ((sqrtSection e).comp Φ) =
      E ≫ (halfTwisted T).ι ≫ dmodPullback (sqrtSection e) :=
    (congrArg ((halfTwisted L).ι ≫ ·) (Prestack.underlyingPullback_comp (deRhamMap (sqrtSection e))
      (deRhamMap Φ))).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hE.symm).trans (Category.assoc _ _ _)))
  exact h ▸ hE'.comp (HalfTwist.isEquivalence_halfTwisted_sqrtSection e)

/-- Some half-twisted D-module on the gerbe of the trivial line is not zero. -/
theorem exists_mem_not_isZeroVertex :
    ∃ F ∈ (halfTwisted (StackLine.trivial (ClassicalPrestack.base k))).obj (op ⦋0⦌),
      ¬ IsZeroVertex (Prestack.QCoh (squareRootGerbe
        (StackLine.trivial (ClassicalPrestack.base k))).deRham : SSet.{u + 1}) F := by
  let T := StackLine.trivial (ClassicalPrestack.base k)
  let O := Prestack.structureSheaf (ClassicalPrestack.base k).deRham
  obtain ⟨φ⟩ := LanglandsTheory.nonempty_pointToBase k
  obtain ⟨s, -, hs⟩ := exists_section_isEquivalence (StackLine.tensorTrivialIso T)
  have hX := StableSheaves.isStableCategory_qcoh (ClassicalPrestack.base k).deRham
  have hP := StableSheaves.isStableCategory_qcoh (Prestack.point k)
  have := (StableSheaves.isStableCategory_qcoh (squareRootGerbe T).deRham).quasicategory
  have := hX.quasicategory
  have := hP.quasicategory
  have : Quasicategory (halfTwisted T : SSet.{u + 1}) := InfinityCat.quasicategory_fullSubcomplex _
  have := isEquivalence_hoFunctor_map hs
  obtain ⟨⟨⟨⟨F, hF⟩⟩⟩, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage
    (F := (hoFunctor.map ((halfTwisted T).ι ≫ dmodPullback s)).toFunctor) (SSet.hoObj O)
  refine ⟨F, hF, fun h => ?_⟩
  have h₁ := isZeroVertex_app_of_preservesSmallColimits
    (FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback (deRhamMap s))
    hX.exists_zero h
  have h₂ := isZeroVertex_app_of_preservesSmallColimits
    (FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback φ) hP.exists_zero
    (isZeroVertex_of_iso (y := O) i h₁)
  have h₃ : (Prestack.underlyingPullback φ).app (op ⦋0⦌) O = Prestack.structureSheaf _ :=
    Subtype.ext (Prestack.pullback_structureSheaf φ)
  exact Prestack.ZeroOnPoint.not_isZeroVertex_structureSheaf (h₃ ▸ h₂)

end Action

/-- Isomorphic lines have the same half-twisted D-modules. -/
theorem exists_isEquivalence_of_iso {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
    {L L' : StackLine X} (i : StackLine.Iso L L') :
    ∃ E : (halfTwisted L' : SSet.{u + 1}) ⟶ halfTwisted L, InfinityCat.IsEquivalence E :=
  (exists_isEquivalence_halfTwisted (map_gerbeNeg L' _ _)
    (isPointEquivalence_squareRootGerbeMap_id (i.trans (.ofId L')))).imp fun _ h => h.2

section Bundles

open AlgebraicGeometry ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (H : Type u) [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] (C : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve C.hom]

/-- The stack of bundles on a curve has a determinant line, and all its determinant lines have the
same half-twisted D-modules. -/
theorem exists_isDetLine_isEquivalence :
    ∃ L : StackLine (bunStack C (hopfGroup k H)), IsDetLine L ∧
      ∀ L' : StackLine (bunStack C (hopfGroup k H)), IsDetLine L' →
        ∃ E : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L', InfinityCat.IsEquivalence E := by
  obtain ⟨L, hL⟩ := exists_isDetLine H C
  refine ⟨L, hL, fun L' hL' => ?_⟩
  obtain ⟨i⟩ := hL'.nonempty_iso hL
  exact exists_isEquivalence_of_iso i

variable {H C} in
/-- For a commutative group, as a torus, the determinant line has a square root, so its half-twisted
D-modules are the D-modules on the stack of bundles. -/
theorem exists_section_isEquivalence_of_isCocomm [Coalgebra.IsCocomm k H]
    {L : StackLine (bunStack C (hopfGroup k H))} (hL : IsDetLine L) :
    ∃ s : (bunStack C (hopfGroup k H)).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory,
      s.comp (squareRootGerbeProj L) = BasedFunctor.id _ ∧
        InfinityCat.IsEquivalence ((halfTwisted L).ι ≫ dmodPullback s) := by
  obtain ⟨i⟩ := LanglandsSpectral.nonempty_iso_trivial_of_isDetLine hL
  exact exists_section_isEquivalence ((StackLine.tensorTrivialIso _).trans i)

end Bundles

end LanglandsStatement.HalfTwistSanity

end
