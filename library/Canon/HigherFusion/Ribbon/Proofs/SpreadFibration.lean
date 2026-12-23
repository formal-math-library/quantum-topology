/-
Fillers of spread tubes with tangles over tangles.
-/
import Canon.HigherFusion.Ribbon.Proofs.TangleNormalField
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.HigherFusion.Ribbon.Proofs.RelativeSpreadTube
import Canon.Lemmas.HigherFusion.Ribbon.SpreadSpace
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Spread tubes with tangles over tangles

An oriented framed tangle over a simplex of parameters, with spread tubes around it on the faces,
has a spread tube around it extending them: the fillers that make forgetting the spread tubes a
trivial fibration.

## Main results

* `HigherFusion.rlp_monomorphisms_of_faces`: trivial fibrations from fillers of faces.
* `HigherFusion.exists_alignedSimplex_faces`: the fillers.
-/

open CategoryTheory Simplicial Opposite HigherBord Set
open scoped ContDiff Topology

noncomputable section

namespace HigherFusion

/-- A map of simplicial sets is a trivial fibration when every simplex of the target is the image
of one with given faces, as soon as these agree on their intersections. -/
theorem rlp_monomorphisms_of_faces {E B : SSet.{0}} (π : E ⟶ B)
    (h₀ : ∀ y : B _⦋0⦌, ∃ x, π.app _ x = y)
    (h : ∀ n (y : B _⦋n + 1⦌) (x : Fin (n + 2) → E _⦋n⦌), (∀ i, π.app _ (x i) = B.δ i y) →
      (∀ i j m (f g : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌),
        f ≫ SimplexCategory.δ i = g ≫ SimplexCategory.δ j → E.map f.op (x i) = E.map g.op (x j)) →
      ∃ z, π.app _ z = y ∧ ∀ i, E.δ i z = x i) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp π := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {u v} sq => ?_⟩
  obtain _ | n := n
  · obtain ⟨x, hx⟩ := h₀ (SSet.yonedaEquiv v)
    exact ⟨⟨{
      l := SSet.yonedaEquiv.symm x
      fac_left := SSet.boundary.hom_ext₀
      fac_right := SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx]) }⟩⟩
  · let x : Fin (n + 2) → E _⦋n⦌ := fun i => SSet.yonedaEquiv (SSet.boundary.ι i ≫ u)
    obtain ⟨z, hz, hzx⟩ := h n (SSet.yonedaEquiv v) x (fun i => by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.w, SSet.boundary.ι_ι_assoc,
        SSet.stdSimplex.yonedaEquiv_δ_comp]) (fun i j m f g hfg => by
      rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_naturality, ← Category.assoc,
        ← Category.assoc]
      refine congrArg (fun a => SSet.yonedaEquiv (a ≫ u)) ((cancel_mono (∂Δ[n + 1]).ι).1 ?_)
      simp only [Category.assoc, SSet.boundary.ι_ι]
      exact ((SSet.stdSimplex.map_comp f (SimplexCategory.δ i)).symm.trans
        (congrArg SSet.stdSimplex.map hfg)).trans (SSet.stdSimplex.map_comp g _))
    exact ⟨⟨{
      l := SSet.yonedaEquiv.symm z
      fac_left := SSet.boundary.hom_ext fun i => SSet.yonedaEquiv.injective (by
        rw [SSet.boundary.ι_ι_assoc, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact hzx i)
      fac_right := SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hz]) }⟩⟩

variable {J : Cell} {p : ℕ}

/-- A spread tube with tangle extending face functions around a tangle. -/
theorem exists_alignedSimplex (y : TangleSimplex J p)
    (d : Ribbon.FaceFunctions (J := J.restrictParam y.param) (Ribbon.curvePoints y.tangle)
      (Ribbon.curveNormal y.tangle))
    (hφ₀ : ∀ j x, x ∉ d.W j → x.2.1 j = 0 → d.φ j x = 0)
    (δ : Fin (p + 1) → SpacePoint p → ℝ)
    (hδ : ∀ j, ContDiffOn ℝ ∞ (fun v => δ j (spaceRetract v))
      (spaceRetract ⁻¹' boxFamily (J.restrictParam y.param).I))
    (hδδ : ∀ i j x, x.2.1 i = 0 → x.2.1 j = 0 → δ i x = δ j x)
    (hclosed : ∀ j, ∀ x ∈ boxFamily (J.restrictParam y.param).I,
      x ∈ closure {z | z ∈ d.W j ∧ ‖d.φ j z‖ ≤ Real.exp (δ j z)} →
        x ∈ d.W j ∧ ‖d.φ j x‖ ≤ Real.exp (δ j x))
    (honto : ∀ j, ∀ x ∈ d.W j, ‖d.φ j x‖ ≤ Real.exp (δ j x) → ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ w : Fin 2 → ℝ, ∃ v, sliceDeriv (d.φ j) x v - (t * sliceDeriv (δ j) x v) • d.φ j x = w ∧
        ((J.restrictParam y.param).InSlab 2 x → v 2 = 0)) :
    ∃ a : AlignedSimplex J p, a.toTangle = y ∧
      ∀ j x, x.2.1 j = 0 → (x ∈ a.W ↔ x ∈ d.W j) ∧ a.φ x = d.φ j x ∧ a.δ x = δ j x := by
  have hI : y.tangle.I = (J.restrictParam y.param).I := y.tangle_I
  obtain ⟨W, φ, δ', hW, hM, hal, hface⟩ := exists_isSpreadTube_relative
    (J := J.restrictParam y.param)
    (Ribbon.isNormalField_curveNormal (J := J.restrictParam y.param) y.tangle)
    (Ribbon.isFamily_curvePoints (J := J.restrictParam y.param) y.tangle hI)
    (Ribbon.curvePoints_subset (J := J.restrictParam y.param) y.tangle hI)
    d hφ₀ δ hδ hδδ hclosed honto
  have h0 : ∀ t : Total 0 3 p, t = (0, t.2) := fun t => Prod.ext (Subsingleton.elim _ _) rfl
  exact ⟨⟨⟨y.param, W, φ, δ', hW⟩, y.tangle, y.tangle_I,
    fun t => by rw [h0 t]; exact hM t.2,
    fun t ht => by rw [h0 t] at ht ⊢; exact hal t.2 ht⟩, rfl, hface⟩

/-- The point of a face under a point of the simplex. -/
def faceBack (j : Fin (p + 2)) : SpacePoint (p + 1) → SpacePoint p :=
  overParam (Function.invFun j.succAbove)

/-- A point on a hyperplane lies over its point of the face. -/
theorem overParam_faceBack (j : Fin (p + 2)) {x : SpacePoint (p + 1)} (hx : x.2.1 j = 0) :
    overParam j.succAbove (faceBack j x) = x :=
  Prod.ext rfl (ExtSimplex.map_faceProj j x.2 hx)

/-- A point over a face is on its hyperplane. -/
theorem overParam_succAbove_apply_self (j : Fin (p + 2)) (z : SpacePoint p) :
    (overParam j.succAbove z).2.1 j = 0 :=
  ExtSimplex.map_succAbove_val_self j z.2

/-- The point of the face of a point over it. -/
theorem faceBack_overParam (j : Fin (p + 2)) (z : SpacePoint p) :
    faceBack j (overParam j.succAbove z) = z :=
  Prod.ext rfl (ExtSimplex.faceProj_map j z.2)

/-- Compatible functions on the faces agree on the intersection of two hyperplanes. -/
theorem faceBack_eq {n : ℕ} {α : Type*} (F : Fin (n + 2) → SpacePoint n → α)
    (hF : ∀ i j m (f g : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌),
      f ≫ SimplexCategory.δ i = g ≫ SimplexCategory.δ j →
        ∀ u : SpacePoint m, F i (overParam f.toOrderHom u) = F j (overParam g.toOrderHom u))
    (i j : Fin (n + 2)) (z : SpacePoint (n + 1)) (hi : z.2.1 i = 0) (hj : z.2.1 j = 0) :
    F i (faceBack i z) = F j (faceBack j z) := by
  wlog hij : i ≤ j generalizing i j
  · exact (this j i hj hi (le_of_not_ge hij)).symm
  rcases hij.eq_or_lt with rfl | hlt
  · rfl
  obtain _ | n := n
  · have h : ∀ k : Fin 2, z.2.1 k = 0 := by
      intro k
      have hi1 : (i : ℕ) = 0 := by omega
      have hj1 : (j : ℕ) = 1 := by omega
      fin_cases k
      · rwa [show i = 0 from Fin.ext hi1] at hi
      · rwa [show j = 1 from Fin.ext hj1] at hj
    exact absurd (z.2.2.symm.trans (Finset.sum_eq_zero fun k _ => h k)) one_ne_zero
  obtain ⟨i', rfl⟩ : ∃ i' : Fin (n + 2), i'.castSucc = i :=
    ⟨⟨i, lt_of_lt_of_le (Fin.lt_def.1 hlt) (Nat.lt_succ_iff.1 j.2)⟩, rfl⟩
  obtain ⟨j', rfl⟩ : ∃ j' : Fin (n + 2), j'.succ = j :=
    Fin.exists_succ_eq.2 fun h => by simp [h] at hlt
  have hij' : i' ≤ j' := Fin.castSucc_lt_succ_iff.1 hlt
  have hfg : SimplexCategory.δ j' ≫ SimplexCategory.δ i'.castSucc =
      SimplexCategory.δ i' ≫ SimplexCategory.δ j'.succ := (SimplexCategory.δ_comp_δ hij').symm
  have hfg' : (i'.castSucc.succAbove ∘ j'.succAbove : Fin (n + 1) → Fin (n + 3)) =
      j'.succ.succAbove ∘ i'.succAbove :=
    funext fun k => congrArg (fun h => h.toOrderHom k) hfg
  -- the point of the face of codimension two
  have hz : (faceBack i'.castSucc z).2.1 j' = 0 := by
    have h := congrArg (fun y => y.2.1 (i'.castSucc.succAbove j'))
      (overParam_faceBack i'.castSucc hi)
    simp only [overParam, ExtSimplex.map_succAbove_val_succAbove] at h
    rw [h, Fin.succAbove_castSucc_of_le _ _ hij']
    exact hj
  let u := faceBack j' (faceBack i'.castSucc z)
  have hu : overParam j'.succAbove u = faceBack i'.castSucc z := overParam_faceBack j' hz
  have hu' : overParam i'.succAbove u = faceBack j'.succ z := by
    rw [← faceBack_overParam j'.succ (overParam i'.succAbove u), ← overParam_comp, ← hfg',
      overParam_comp, hu, overParam_faceBack _ hi]
  exact (congrArg (F _) hu).symm.trans ((hF i'.castSucc j'.succ n (SimplexCategory.δ j')
    (SimplexCategory.δ i') hfg u).trans (congrArg (F _) hu'))

/-- The values of compatible spread tubes on the intersection of two hyperplanes agree. -/
theorem faceBack_agree {n : ℕ} (x : Fin (n + 2) → SpreadSimplex J n)
    (hx : ∀ i j m (f g : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌),
      f ≫ SimplexCategory.δ i = g ≫ SimplexCategory.δ j →
        (x i).restrict f.toOrderHom = (x j).restrict g.toOrderHom)
    (i j : Fin (n + 2)) (z : SpacePoint (n + 1)) (hi : z.2.1 i = 0) (hj : z.2.1 j = 0) :
    (faceBack i z ∈ (x i).W ↔ faceBack j z ∈ (x j).W) ∧
      (x i).φ (faceBack i z) = (x j).φ (faceBack j z) ∧
      (x i).δ (faceBack i z) = (x j).δ (faceBack j z) :=
  ⟨iff_of_eq (faceBack_eq (fun k u => u ∈ (x k).W)
      (fun i j m f g h u => propext (Set.ext_iff.1 (congrArg SpreadSimplex.W (hx i j m f g h)) u))
      i j z hi hj),
    faceBack_eq (fun k => (x k).φ)
      (fun i j m f g h => congrFun (congrArg SpreadSimplex.φ (hx i j m f g h))) i j z hi hj,
    faceBack_eq (fun k => (x k).δ)
      (fun i j m f g h => congrFun (congrArg SpreadSimplex.δ (hx i j m f g h))) i j z hi hj⟩

/-- A tangle over a point has a spread tube around it. -/
theorem exists_alignedSimplex_zero (y : TangleSimplex J 0) :
    ∃ a : AlignedSimplex J 0, a.toTangle = y := by
  have h1 : ∀ (j : Fin (0 + 1)) (z : SpacePoint 0), z.2.1 j ≠ 0 := fun j z h => by
    have := z.2.2
    rw [Fin.sum_univ_one, ← Subsingleton.elim (α := Fin 1) j 0, h] at this
    exact zero_ne_one this
  obtain ⟨a, ha, -⟩ := exists_alignedSimplex y
    { W := fun _ => ∅
      φ := fun _ _ => 0
      isOpen := fun _ => ⟨∅, isOpen_empty, (empty_inter _).symm⟩
      subset := fun _ => empty_subset _
      smooth := fun _ z hz => hz.elim
      overlap := fun _ _ z hz => hz.elim
      mem := fun j z _ hz => absurd hz (h1 j z)
      eq_zero_iff := fun _ z hz => hz.elim
      deriv := fun _ z hz => hz.elim
      surjective := fun _ z hz => hz.elim
      horizontal := fun _ z hz => hz.elim }
    (fun _ _ _ _ => rfl) (fun _ _ => 0) (fun _ => contDiffOn_const) (fun _ _ _ _ _ => rfl)
    (fun j z _ hz => by simp at hz) (fun _ z hz => hz.elim)
  exact ⟨a, ha⟩

/-- A tangle over a simplex has a spread tube around it with given compatible faces. -/
theorem exists_alignedSimplex_faces {n : ℕ} (y : TangleSimplex J (n + 1))
    (x : Fin (n + 2) → AlignedSimplex J n)
    (hx : ∀ j, (x j).toTangle = y.restrict (SimplexCategory.δ j).toOrderHom)
    (hcompat : ∀ i j m (f g : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌),
      f ≫ SimplexCategory.δ i = g ≫ SimplexCategory.δ j →
        (x i).restrict f.toOrderHom = (x j).restrict g.toOrderHom) :
    ∃ a : AlignedSimplex J (n + 1),
      a.toTangle = y ∧ ∀ j, a.restrict (SimplexCategory.δ j).toOrderHom = x j := by
  have hT : ∀ j, (x j).tangle = y.tangle.spatial j.succAbove := fun j =>
    congrArg TangleSimplex.tangle (hx j)
  have hθ : ∀ j, (x j).param = y.param.comp (Fin.succAboveOrderEmb j).toOrderHom := fun j =>
    congrArg TangleSimplex.param (hx j)
  have hS : ∀ i j m (f g : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌),
      f ≫ SimplexCategory.δ i = g ≫ SimplexCategory.δ j →
        (x i).toSpreadSimplex.restrict f.toOrderHom =
          (x j).toSpreadSimplex.restrict g.toOrderHom :=
    fun i j m f g h => congrArg AlignedSimplex.toSpreadSimplex (hcompat i j m f g h)
  let K := J.restrictParam y.param
  -- points of a hyperplane in the boxes and slabs of its face
  have hbox : ∀ (j : Fin (n + 2)) (u : SpacePoint n),
      u ∈ boxFamily (J.restrictParam (x j).param).I ↔ overParam j.succAbove u ∈ boxFamily K.I :=
    fun j u => by
      rw [hθ j]
      exact mem_box_restrictParam_comp y.param (Fin.succAboveOrderEmb j).toOrderHom u
  have hslab : ∀ (j : Fin (n + 2)) (i : Fin 3) (u : SpacePoint n),
      (J.restrictParam (x j).param).InSlab i u ↔ K.InSlab i (overParam j.succAbove u) :=
    fun j i u => by
      rw [hθ j]
      exact inSlab_restrictParam_comp y.param (Fin.succAboveOrderEmb j).toOrderHom i u
  have hbox' : ∀ (j : Fin (n + 2)) (z : SpacePoint (n + 1)), z.2.1 j = 0 →
      (faceBack j z ∈ boxFamily (J.restrictParam (x j).param).I ↔ z ∈ boxFamily K.I) :=
    fun j z hz => (hbox j _).trans
      (iff_of_eq (congrArg (· ∈ boxFamily K.I) (overParam_faceBack j hz)))
  have hslab' : ∀ (j : Fin (n + 2)) (i : Fin 3) (z : SpacePoint (n + 1)), z.2.1 j = 0 →
      ((J.restrictParam (x j).param).InSlab i (faceBack j z) ↔ K.InSlab i z) :=
    fun j i z hz => (hslab j i _).trans
      (iff_of_eq (congrArg (K.InSlab i) (overParam_faceBack j hz)))
  let Wf : Fin (n + 2) → Set (SpacePoint (n + 1)) := fun j =>
    faceBack j ⁻¹' (x j).W ∩ {z | z.2.1 j = 0}
  let φf : Fin (n + 2) → SpacePoint (n + 1) → Fin 2 → ℝ := fun j z => (x j).φ (faceBack j z)
  let σ : Fin (n + 2) → ExtSimplex (n + 1) → ExtSimplex (n + 1) := fun j s =>
    ExtSimplex.map j.succAbove (ExtSimplex.faceProj j s)
  let δf : Fin (n + 2) → SpacePoint (n + 1) → ℝ := fun j z =>
    (x j).δ (faceBack j (boxMove K z (σ j z.2)))
  have hδf : ∀ j z, z.2.1 j = 0 → δf j z = (x j).δ (faceBack j z) := fun j z hz => by
    exact congrArg (fun w => (x j).δ (faceBack j w))
      ((congrArg (boxMove K z) (ExtSimplex.map_faceProj j z.2 hz)).trans (boxMove_self (J := K) z))
  have hsl : ∀ j z v, z.2.1 j = 0 → sliceDeriv (δf j) z v =
      sliceDeriv (x j).δ (faceBack j z) v := fun j z v hz => by
    refine DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq
      (Filter.Eventually.of_forall fun w => ?_)) v
    exact hδf j (w, z.2) hz
  have hmemM : ∀ j z, z.2.1 j = 0 →
      (z ∈ Ribbon.curvePoints (J := K) y.tangle ↔
        ((0, faceBack j z) : Total 0 3 n) ∈ (x j).tangle.M) := fun j z hz => by
    rw [hT j]
    change _ ↔ ((0, overParam j.succAbove (faceBack j z)) : Total 0 3 (n + 1)) ∈ y.tangle.M
    rw [overParam_faceBack j hz]
    exact Iff.rfl
  obtain ⟨a, ha, hface⟩ := exists_alignedSimplex y
    { W := Wf
      φ := φf
      isOpen := fun j => ⟨faceBack j ⁻¹' (x j).W,
        (x j).isSpreadTube.isOpen.preimage (continuous_overParam _), rfl⟩
      subset := fun j z hz => by
        have h := (x j).isSpreadTube.subset hz.1
        exact ⟨(hbox' j z hz.2).1 h.1, fun hs => h.2.1 ((hslab' j 0 z hz.2).2 hs),
          fun hs => h.2.2 ((hslab' j 1 z hz.2).2 hs)⟩
      smooth := fun j z hz => ⟨faceBack j ⁻¹' (x j).W, φf j,
        (x j).isSpreadTube.isOpen.preimage (continuous_overParam _), hz.1,
        contDiffOn_comp_overParam _ (x j).isSpreadTube.smooth, fun _ _ => rfl⟩
      overlap := fun i j z hz hzi => by
        obtain ⟨e₁, e₂, -⟩ := faceBack_agree _ hS i j z hzi hz.2
        exact ⟨⟨e₁.2 hz.1, hzi⟩, e₂⟩
      mem := fun j z hzM hz => ⟨(((x j).mem_iff _).1 ((hmemM j z hz).1 hzM)).1, hz⟩
      eq_zero_iff := fun j z hz => by
        rw [hmemM j z hz.2, (x j).mem_iff]
        exact ⟨fun h => ⟨hz.1, h⟩, fun h => h.2⟩
      deriv := fun j z hz hzM => by
        have hM := (hmemM j z hz.2).1 hzM
        have := (x j).aligned _ hM
        rw [hT j] at hM
        have e : (x j).tangle.normal (0, faceBack j z) =
            Ribbon.curveNormal (J := K) y.tangle z := by
          rw [hT j, OrientedTangSimplex.spatial_normal _ _ hM]
          exact congrArg (fun u => y.tangle.normal ((0 : Fin 0 → ℝ), u))
            (overParam_faceBack j hz.2)
        rw [e] at this
        exact this
      surjective := fun j z hz w => ((x j).isSpreadTube.submersion _ hz.1 w).imp fun v hv => hv.1
      horizontal := fun j z hz hs w => by
        obtain ⟨v, hv, hv'⟩ := (x j).isSpreadTube.submersion _ hz.1 w
        exact ⟨v, hv' ((hslab' j 2 z hz.2).2 hs), hv⟩ }
    (fun j z hz hj => (x j).isSpreadTube.eq_zero _ fun h => hz ⟨h, hj⟩) δf
    (fun j => by
      have hσ : ExtSimplex.IsSmooth fun s => (σ j s).1 :=
        ⟨fun v => ExtSimplex.pushforward j.succAbove
          (ExtSimplex.pushforward (Function.invFun j.succAbove) v),
          (ExtSimplex.pushforward _).contDiff.comp (ExtSimplex.pushforward _).contDiff,
          fun _ => rfl⟩
      refine ((contDiffOn_comp_overParam (Function.invFun j.succAbove)
        (x j).isSpreadTube.smooth_log).comp (contDiffOn_boxMove (J := K) hσ)
          fun v hv => ?_).congr fun v _ => ?_
      · have hb := boxMove_mem (J := K) hv (σ j (spaceRetract v).2)
        have he : spaceRetract ((boxMove K (spaceRetract v) (σ j (spaceRetract v).2)).1,
            (σ j (spaceRetract v).2).1) = boxMove K (spaceRetract v) (σ j (spaceRetract v).2) :=
          Prod.ext rfl (retractToSimplex_val (σ j (spaceRetract v).2))
        exact (congrArg (fun u => overParam (Function.invFun j.succAbove) u ∈
          boxFamily (J.restrictParam (x j).param).I) he).mpr
            ((hbox' j _ (ExtSimplex.map_succAbove_val_self j _)).2 hb)
      · have he : spaceRetract ((boxMove K (spaceRetract v) (σ j (spaceRetract v).2)).1,
            (σ j (spaceRetract v).2).1) = boxMove K (spaceRetract v) (σ j (spaceRetract v).2) :=
          Prod.ext rfl (retractToSimplex_val (σ j (spaceRetract v).2))
        exact (congrArg (fun u => (x j).δ (overParam (Function.invFun j.succAbove) u)) he).symm)
    (fun i j z hi hj => by
      rw [hδf i z hi, hδf j z hj]
      exact (faceBack_agree _ hS i j z hi hj).2.2)
    (fun j z hzb hz => by
      have hzj : z.2.1 j = 0 := closure_minimal (fun u hu => hu.1.2)
        (isClosed_eq ((continuous_apply j).comp' (continuous_subtype_val.comp' continuous_snd))
          continuous_const) hz
      have hsub : {u | u ∈ Wf j ∧ ‖φf j u‖ ≤ Real.exp (δf j u)} ⊆ faceBack j ⁻¹'
          {u | u ∈ (x j).W ∧ ‖(x j).φ u‖ ≤ Real.exp ((x j).δ u)} := fun u hu =>
        ⟨hu.1.1, by rw [← hδf j u hu.1.2]; exact hu.2⟩
      obtain ⟨h₁, h₂⟩ := (x j).isSpreadTube.closed (faceBack j z)
        ((hbox' j z hzj).2 hzb)
        ((continuous_overParam (Function.invFun j.succAbove)).closure_preimage_subset _
          (closure_mono hsub hz))
      exact ⟨⟨h₁, hzj⟩, by rw [hδf j z hzj]; exact h₂⟩)
    (fun j z hz hle t ht w => by
      rw [hδf j z hz.2] at hle
      by_cases hs : K.InSlab 2 z
      · obtain ⟨v, hv2, hv⟩ := (x j).isSpreadTube.onto_horizontal _ hz.1 hle
          ((hslab' j 2 z hz.2).2 hs) t ht w
        exact ⟨v, by rw [hsl j z v hz.2]; exact hv, fun _ => hv2⟩
      · obtain ⟨v, hv⟩ := (x j).isSpreadTube.onto _ hz.1 hle t ht w
        exact ⟨v, by rw [hsl j z v hz.2]; exact hv, fun h => absurd h hs⟩)
  refine ⟨a, ha, fun j => ?_⟩
  have hat : a.tangle = y.tangle := congrArg TangleSimplex.tangle ha
  have haθ : a.param = y.param := congrArg TangleSimplex.param ha
  refine AlignedSimplex.ext' (SpreadSimplex.ext' ?_ (Set.ext fun u => ?_) (funext fun u => ?_)
    (funext fun u => ?_)) ?_
  · change a.param.comp _ = _
    rw [haθ, hθ j]
    rfl
  · have h := (hface j _ (overParam_succAbove_apply_self j u)).1
    refine h.trans ⟨fun hu => ?_, fun hu => ⟨?_, overParam_succAbove_apply_self j u⟩⟩
    · simpa [Wf, faceBack_overParam] using hu.1
    · simpa [faceBack_overParam] using hu
  · exact ((hface j _ (overParam_succAbove_apply_self j u)).2.1).trans
      (congrArg (x j).φ (faceBack_overParam j u))
  · refine ((hface j _ (overParam_succAbove_apply_self j u)).2.2).trans ?_
    rw [hδf j _ (overParam_succAbove_apply_self j u), faceBack_overParam]
  · change a.tangle.spatial _ = _
    rw [hat, hT j]
    rfl

end HigherFusion
