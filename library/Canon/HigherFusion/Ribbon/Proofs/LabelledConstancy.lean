import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.Tangle.Higher.Globular
import Canon.Lemmas.Tangle.Higher.PointBoundary
import Canon.TangleGeneral.Labels.Proofs.Point

/-!
# Constancy of labelled tangles

Whatever the label map, labelled tangles behave at an index `0` as framed tangles do: behind it
they are essentially constant, by sliding intervals over which the projection is submersive, and
in the first directions the level consists of empty tangles only, so it is weakly contractible.

## Main results

* `HigherFusion.isEssentiallyConstant_freeze_labelled`
* `HigherFusion.isWeakEquivalence_toUnit_labelled`
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open HigherBord HigherTangle TangleGeneral.Labels

open scoped Manifold ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion

variable {r e n l m : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {k k' : Fin (e + n) → ℕ}

/-- The part of a labelled family over smaller boxes with intervals over which it is cut
submersively. -/
def labelledCut (σ : LabelledSimplex a k l) (J : ∀ i : Fin (e + n), IntSimplex (k' i) l)
    (hJ : boxFamily J ⊆ boxFamily σ.I)
    (hcut : ∀ i j, ∀ x ∈ σ.M, x.2 ∈ boxFamily J → (J i).a j x.2.2 ≤ x.2.1 i →
      x.2.1 i ≤ (J i).b j x.2.2 →
      IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) (cutProj r (e + n) l i)
        (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient) :
    LabelledSimplex a k' l where
  I := J
  M := σ.M ∩ Prod.snd ⁻¹' boxFamily J
  subset_box _ hx := hx.2
  isBounded := σ.simplicial_isBounded _
  isClosed x hx hbox :=
    ⟨σ.isClosed x (closure_mono Set.inter_subset_left hx) (hJ hbox), hbox⟩
  proper K hK hKc := by
    rw [show σ.M ∩ Prod.snd ⁻¹' boxFamily J ∩ Prod.snd ⁻¹' K = σ.M ∩ Prod.snd ⁻¹' K from
      Set.ext fun x => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hK h.2⟩, h.2⟩⟩]
    exact σ.proper K (hK.trans hJ) hKc
  submersion x hx := σ.simplicial_submersion J x hx.1 hx.2
  cut_submersive i j x hx h1 h2 := by
    obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r J
    rw [Total.image_inter_box σ.M J hW]
    exact (hcut i j x hx.1 hx.2 h1 h2).inter_open hWo ((hW x).2 hx.2)
  isSubmanifold s x hx := (σ.isSubmanifold s x hx.1).imp fun F hF =>
    (isLocalEquationAt_inter_iff (isOpen_setOf_mem_boxFamily r J s) hx.2 F).mpr hF
  label := σ.label.comp ⟨fun q => ⟨q.1, q.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  toSubmodule_label q :=
    (σ.toSubmodule_label ⟨q.1, q.2.1⟩).trans
      (congrArg (fun T => (Submodule.map _ (Submodule.prod T ⊤))ᗮ) (tangentSpaceAt_inter_of_isOpen
        (isOpen_setOf_mem_boxFamily r J q.1.2) q.2.2).symm)

/-- Over an interval of a direction a family is submersive onto the coordinates from any later
direction on. -/
theorem labelled_cut_submersive_of_le (σ : LabelledSimplex a k l) {i i' : Fin (e + n)}
    (hii : i ≤ i') (j : Fin (k i + 1)) (x : Total r (e + n) l) (hx : x ∈ σ.M)
    (h1 : (σ.I i).a j x.2.2 ≤ x.2.1 i) (h2 : x.2.1 i ≤ (σ.I i).b j x.2.2) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) (cutProj r (e + n) l i')
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  let q : ({j : Fin (e + n) // i ≤ j} → ℝ) × (Fin (l + 1) → ℝ) →ₗ[ℝ]
      ({j : Fin (e + n) // i' ≤ j} → ℝ) × (Fin (l + 1) → ℝ) :=
    ((LinearMap.funLeft ℝ ℝ fun j => (⟨j.1, hii.trans j.2⟩ : {j : Fin (e + n) // i ≤ j}))).prodMap
      LinearMap.id
  rw [← show q.comp (cutProj r (e + n) l i) = cutProj r (e + n) l i' from rfl]
  refine (σ.cut_submersive i j x hx h1 h2).mono q (fun w' hw' => ?_) fun w hw => ⟨trivial, hw.2⟩
  refine ⟨(fun j => if h : i' ≤ j.1 then w'.1 ⟨j.1, h⟩ else 0, w'.2),
    ⟨Submodule.mem_top, hw'.2⟩, Prod.ext (funext fun j => ?_) rfl⟩
  exact dif_pos j.2

/-- The labelled family whose intervals have slid towards a selection of them that fixes the
directions before one with a single interval. -/
def labelledSlide (σ : LabelledSimplex a k l) {i : Fin (e + n)} (hi : k i = 0)
    (g : ∀ i : Fin (e + n), Fin (k i + 1) →o Fin (k i + 1)) (hg : ∀ j, j < i → g j = OrderHom.id)
    (c : Fin (l + 1) → ℝ) : LabelledSimplex a k l :=
  labelledCut σ (fun j => IntSimplex.conv c (σ.I j) ((σ.I j).reindex (g j)))
    (boxFamily_conv_reindex_subset c σ.I g) fun i' j x hx _ h1 h2 => by
      rcases lt_or_ge i' i with h | h
      · simp only [hg i' h, IntSimplex.reindex_id, IntSimplex.conv_self] at h1 h2
        exact σ.cut_submersive i' j x hx h1 h2
      · obtain ⟨ha, hb⟩ := σ.subset_box x hx i
        refine labelled_cut_submersive_of_le σ h 0 x hx ha.le ?_
        rw [show (0 : Fin (k i + 1)) = Fin.last (k i) from Fin.ext hi.symm]
        exact hb.le

/-- Sliding commutes with restriction of the parameter. -/
theorem labelledSlide_spatial (f : Fin (m + 1) → Fin (l + 1)) (σ : LabelledSimplex a k l)
    {i : Fin (e + n)} (hi : k i = 0) (g : ∀ i : Fin (e + n), Fin (k i + 1) →o Fin (k i + 1))
    (hg : ∀ j, j < i → g j = OrderHom.id) (c : Fin (l + 1) → ℝ) :
    (labelledSlide σ hi g hg c).spatial f = labelledSlide (σ.spatial f) hi g hg (c ∘ f) := by
  have hI : (fun j => (IntSimplex.conv c (σ.I j) ((σ.I j).reindex (g j))).spatial f) =
      fun j => IntSimplex.conv (c ∘ f) ((σ.I j).spatial f) (((σ.I j).spatial f).reindex (g j)) :=
    funext fun j => IntSimplex.conv_spatial f c _ _
  refine LabelledSimplex.ext_label (PBordSimplex.ext hI ?_) fun q _ _ => σ.label_congr rfl
  exact congrArg (fun B => Total.map f ⁻¹' σ.M ∩ Prod.snd ⁻¹' B) (congrArg boxFamily hI)

/-- Sliding with weight `0` does nothing, and with weight `1` selects the intervals. -/
theorem labelledSlide_ends (σ : LabelledSimplex a k l) {i : Fin (e + n)} (hi : k i = 0)
    (g : ∀ i : Fin (e + n), Fin (k i + 1) →o Fin (k i + 1)) (hg : ∀ j, j < i → g j = OrderHom.id)
    (c : Fin (l + 1) → ℝ) :
    ((∀ j, c j = 0) → labelledSlide σ hi g hg c = σ) ∧
      ((∀ j, c j = 1) → labelledSlide σ hi g hg c = σ.reindex g) := by
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hI : (fun j => IntSimplex.conv c (σ.I j) ((σ.I j).reindex (g j))) = σ.I :=
      funext fun j => IntSimplex.conv_eq_left hc _ _
    refine LabelledSimplex.ext_label (PBordSimplex.ext hI ?_) fun q _ _ => σ.label_congr rfl
    change σ.M ∩ Prod.snd ⁻¹' boxFamily _ = σ.M
    rw [hI]
    exact Set.inter_eq_left.2 σ.subset_box
  · have hI : (fun j => IntSimplex.conv c (σ.I j) ((σ.I j).reindex (g j))) =
        fun j => (σ.I j).reindex (g j) :=
      funext fun j => IntSimplex.conv_eq_right hc _ _
    exact LabelledSimplex.ext_label (PBordSimplex.ext hI
      (congrArg (fun B => σ.M ∩ Prod.snd ⁻¹' B) (congrArg boxFamily hI)))
      fun q _ _ => σ.label_congr rfl

variable (a)

/-- An endomorphism of a level with a single interval in the direction `i` that fixes the
directions before `i` acts on labelled tangles as a map homotopic to the identity. -/
theorem mk_map_labelled_eq_id (x : Fin (e + n) → SimplexCategory) {i : Fin (e + n)}
    (hi : (x i).len = 0) (g : x ⟶ x) (hg : ∀ j, j < i → g j = 𝟙 (x j)) :
    HigherCat.HomotopyClass.mk ((Labelled a).map g.op) =
      HigherCat.HomotopyClass.mk (𝟙 ((Labelled a).obj (op x))) := by
  let G := fun j => (g j).toOrderHom
  have hG : ∀ j, j < i → G j = OrderHom.id := fun j hj => by simp only [G, hg j hj]; rfl
  let H : (Labelled a).obj (op x) ⊗ (Δ[1] : SSet.{0}) ⟶ (Labelled a).obj (op x) :=
    { app := fun L => TypeCat.ofHom fun p => labelledSlide p.1 hi G hG
        fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)
      naturality := fun L L' f => by
        ext p : 3
        simp only [TypeCat.Fun.toFun_apply, types_comp_apply]
        exact (labelledSlide_spatial f.unop.toOrderHom p.1 hi G hG
          (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ))).symm }
  refine (HigherCat.HomotopyClass.mk_eq_of_homotopy
    (⟨{ h := H
        h₀ := ?_
        h₁ := ?_
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }⟩ : Nonempty (SSet.Homotopy (𝟙 _) ((Labelled a).map g.op))).some).symm
  · ext L σ
    exact (labelledSlide_ends σ hi G hG
      (fun j => (((SSet.stdSimplex.objEquiv (SSet.ι₀.app L σ).2).toOrderHom j : ℕ) : ℝ))).1
      fun j => Nat.cast_zero
  · ext L σ
    exact (labelledSlide_ends σ hi G hG
      (fun j => (((SSet.stdSimplex.objEquiv (SSet.ι₁.app L σ).2).toOrderHom j : ℕ) : ℝ))).2
      fun j => Nat.cast_one

/-- **Labelled tangles are essentially constant behind an index `0`.** -/
theorem isEssentiallyConstant_freeze_labelled (i : Fin (e + n))
    (k : Fin (e + n) → SimplexCategory) :
    HigherCat.IsEssentiallyConstant ((HigherCat.freezeFunctor i k).op ⋙ Labelled a) := by
  intro y
  let F := HigherCat.freezeFunctor i k
  let v : HigherCat.zeroIndex (e + n) ⟶ y := fun j => SimplexCategory.const ⦋0⦌ (y j) 0
  have hv : v ≫ HigherCat.toZero y = 𝟙 _ := funext fun _ => Subsingleton.elim _ _
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ ((Labelled a).map (F.map v).op) ?_ ?_
  · change HigherCat.HomotopyClass.mk
      ((Labelled a).map (F.map (HigherCat.toZero y)).op ≫ (Labelled a).map (F.map v).op) = _
    rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, hv, CategoryTheory.Functor.map_id,
      op_id, CategoryTheory.Functor.map_id]
    rfl
  · change HigherCat.HomotopyClass.mk
      ((Labelled a).map (F.map v).op ≫ (Labelled a).map (F.map (HigherCat.toZero y)).op) = _
    rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp]
    refine mk_map_labelled_eq_id a (F.obj y) (i := i) ?_ _ fun j hj => ?_
    · simp [F, HigherCat.freezeFunctor]
    · simp only [F, HigherCat.freezeFunctor, Functor.pi'_map]
      have h := Functor.congr_hom (if_pos hj : (if j < i then
        (Functor.const (Fin (e + n) → SimplexCategory)).obj (k j) else if j = i then
          (Functor.const _).obj ⦋0⦌ else Pi.eval (fun _ => SimplexCategory) j) = _)
        (HigherCat.toZero y ≫ v)
      rw [h]
      simp
      rfl

/-- At a level with a single interval in one of the first `e` directions labelled tangles are
empty, so the level is weakly contractible. -/
theorem isWeakEquivalence_toUnit_labelled (K : (Fin (e + n) → SimplexCategory)ᵒᵖ)
    (i : Fin (e + n)) (hi : (i : ℕ) < e) (hK : (K.unop i).len = 0) :
    HigherCat.IsWeakEquivalence (toUnit ((Labelled a).obj K)) := by
  let p : (Labelled a).obj K ⟶ (IntN (e + n)).obj K :=
    { app := fun _ => TypeCat.ofHom fun σ => σ.I
      naturality := fun _ _ _ => rfl }
  refine HigherCat.isWeakEquivalence_toUnit_of_retract p ((emptyLabelled a).app K) ?_
    (IntN.isWeakEquivalence_toUnit (e + n) K)
  ext L : 3
  funext σ
  exact (LabelledSimplex.eq_empty σ (σ.toPBordSimplex.M_eq_empty i (by omega) hK)).symm

end HigherFusion

end
