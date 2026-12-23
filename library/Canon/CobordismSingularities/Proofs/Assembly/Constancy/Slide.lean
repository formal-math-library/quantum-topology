import Canon.Bordism.Higher.Structured
import Canon.HigherCat.NFold
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Sliding the intervals of structured bordisms

At a level with a single interval in a direction a family of bordisms is submersive, over all its
points, onto the times from this direction on. So it may be cut down to the boxes of the
intervals slid towards a selection of them that fixes the earlier directions. A space of tuples
with such slides, natural in the parameter, is globular: essentially constant behind an
index `0`.

## Main definitions

* `CobordismSingularities.Constancy.slideIntervals`: the slid intervals.

## Main results

* `CobordismSingularities.Constancy.isEssentiallyConstant_freeze_of_homotopic`: globularity from
  endomorphisms of levels that act as the identity up to homotopy.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Bundle Simplicial
  HigherBord

namespace CobordismSingularities.Constancy

variable {r n d l l' m : ℕ} {k k' : Fin d → ℕ}

/-- The intervals slid towards the selection by `g`, with the weights `c` at the vertices. -/
noncomputable def slideIntervals (c : Fin (l + 1) → ℝ) (I : ∀ i : Fin d, IntSimplex (k i) l)
    (g : ∀ i : Fin d, Fin (k i + 1) →o Fin (k i + 1)) : ∀ i : Fin d, IntSimplex (k i) l :=
  fun i => IntSimplex.conv c (I i) ((I i).reindex (g i))

/-- The slid boxes lie in the boxes. -/
theorem boxFamily_slideIntervals_subset (c : Fin (l + 1) → ℝ)
    (I : ∀ i : Fin d, IntSimplex (k i) l) (g : ∀ i : Fin d, Fin (k i + 1) →o Fin (k i + 1)) :
    boxFamily (slideIntervals c I g) ⊆ boxFamily I := by
  intro q hq i
  obtain ⟨h1, h2⟩ := hq i
  have h0 := Real.smoothTransition.nonneg (ExtSimplex.affine c q.2)
  have ha := mul_le_mul_of_nonneg_left ((I i).a_mono 0 (g i 0) (Fin.zero_le _) q.2) h0
  have hb := mul_le_mul_of_nonneg_left
    ((I i).b_mono (g i (Fin.last (k i))) (Fin.last (k i)) (Fin.le_last _) q.2) h0
  change (1 - _) * (I i).a 0 q.2 + _ * (I i).a (g i 0) q.2 < _ at h1
  change _ < (1 - _) * (I i).b (Fin.last (k i)) q.2 +
    _ * (I i).b (g i (Fin.last (k i))) q.2 at h2
  constructor <;> nlinarith

/-- Sliding commutes with restriction of the parameter. -/
theorem slideIntervals_spatial (f : Fin (l' + 1) → Fin (l + 1)) (c : Fin (l + 1) → ℝ)
    (I : ∀ i : Fin d, IntSimplex (k i) l) (g : ∀ i : Fin d, Fin (k i + 1) →o Fin (k i + 1)) :
    (fun i => (slideIntervals c I g i).spatial f) =
      slideIntervals (c ∘ f) (fun i => (I i).spatial f) g :=
  funext fun _ => IntSimplex.conv_spatial f c _ _

/-- With the weight `0` at all vertices nothing slides. -/
theorem slideIntervals_zero {c : Fin (l + 1) → ℝ} (hc : ∀ j, c j = 0)
    (I : ∀ i : Fin d, IntSimplex (k i) l) (g : ∀ i : Fin d, Fin (k i + 1) →o Fin (k i + 1)) :
    slideIntervals c I g = I :=
  funext fun _ => IntSimplex.conv_eq_left hc _ _

/-- With the weight `1` at all vertices the intervals are selected. -/
theorem slideIntervals_one {c : Fin (l + 1) → ℝ} (hc : ∀ j, c j = 1)
    (I : ∀ i : Fin d, IntSimplex (k i) l) (g : ∀ i : Fin d, Fin (k i + 1) →o Fin (k i + 1)) :
    slideIntervals c I g = fun i => (I i).reindex (g i) :=
  funext fun _ => IntSimplex.conv_eq_right hc _ _

/-- Where a family lies over an interval of the direction `i` it is submersive onto the times
from any later direction on. -/
theorem cut_submersive_of_le (σ : PBordSimplex r n d k l) {i i' : Fin d} (hii : i ≤ i')
    (j : Fin (k i + 1)) (x : Total r d l) (hx : x ∈ σ.M) (h1 : (σ.I i).a j x.2.2 ≤ x.2.1 i)
    (h2 : x.2.1 i ≤ (σ.I i).b j x.2.2) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) (cutProj r d l i')
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  let q : ({j : Fin d // i ≤ j} → ℝ) × (Fin (l + 1) → ℝ) →ₗ[ℝ]
      ({j : Fin d // i' ≤ j} → ℝ) × (Fin (l + 1) → ℝ) :=
    ((LinearMap.funLeft ℝ ℝ fun j => (⟨j.1, hii.trans j.2⟩ : {j : Fin d // i ≤ j}))).prodMap
      LinearMap.id
  have hq : q.comp (cutProj r d l i) = cutProj r d l i' := rfl
  rw [← hq]
  refine (σ.cut_submersive i j x hx h1 h2).mono q (fun w' hw' => ?_) fun w hw => ⟨trivial, hw.2⟩
  refine ⟨(fun j => if h : i' ≤ j.1 then w'.1 ⟨j.1, h⟩ else 0, w'.2),
    ⟨Submodule.mem_top, hw'.2⟩, Prod.ext (funext fun j => ?_) rfl⟩
  exact dif_pos j.2

/-- The part of a family over a smaller family of boxes, with new intervals over which it is cut
submersively. -/
def cutDown (σ : PBordSimplex r n d k l) (J : ∀ i : Fin d, IntSimplex (k' i) l)
    (hJ : boxFamily J ⊆ boxFamily σ.I)
    (hcut : ∀ i j, ∀ x ∈ σ.M, (J i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (J i).b j x.2.2 →
      IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) (cutProj r d l i)
        (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient) :
    PBordSimplex r n d k' l where
  I := J
  M := σ.M ∩ Prod.snd ⁻¹' boxFamily J
  subset_box _ hx := hx.2
  isBounded := σ.simplicial_isBounded _
  isClosed x hx hbox :=
    ⟨σ.isClosed x (closure_mono Set.inter_subset_left hx) (hJ hbox), hbox⟩
  proper K hK hKc := by
    have h : σ.M ∩ Prod.snd ⁻¹' boxFamily J ∩ Prod.snd ⁻¹' K = σ.M ∩ Prod.snd ⁻¹' K := by
      ext x
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hK h.2⟩, h.2⟩⟩
    rw [h]
    exact σ.proper K (hK.trans hJ) hKc
  submersion x hx := σ.simplicial_submersion J x hx.1 hx.2
  cut_submersive i j x hx h1 h2 := by
    obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r J
    rw [Total.image_inter_box σ.M J hW]
    exact (hcut i j x hx.1 h1 h2).inter_open hWo ((hW x).2 hx.2)

/-- An operation on the simplices with a weight at each vertex, natural in the simplex, that does
nothing at the weight `0` and is `φ` at the weight `1`, deforms the identity to `φ`. -/
theorem mk_eq_id_of_weighted {A : SSet.{0}} (φ : A ⟶ A)
    (h : ∀ L, A.obj L → (Fin (L.unop.len + 1) → ℝ) → A.obj L)
    (hmap : ∀ {L L'} (f : L ⟶ L') (p : A.obj L) (w : Fin (L.unop.len + 1) → ℝ),
      A.map f (h L p w) = h L' (A.map f p) (w ∘ f.unop.toOrderHom))
    (hzero : ∀ L (p : A.obj L) (w : Fin (L.unop.len + 1) → ℝ), (∀ v, w v = 0) → h L p w = p)
    (hone : ∀ L (p : A.obj L) (w : Fin (L.unop.len + 1) → ℝ), (∀ v, w v = 1) →
      h L p w = φ.app L p) :
    HigherCat.HomotopyClass.mk φ = HigherCat.HomotopyClass.mk (𝟙 A) := by
  let H : A ⊗ (Δ[1] : SSet.{0}) ⟶ A :=
    { app := fun L => TypeCat.ofHom fun p => h L p.1
        (fun v => (((SSet.stdSimplex.objEquiv p.2).toOrderHom v : ℕ) : ℝ))
      naturality := fun L L' f => by
        ext p : 3
        simp only [TypeCat.Fun.toFun_apply, types_comp_apply]
        exact (hmap f p.1
          (fun v => (((SSet.stdSimplex.objEquiv p.2).toOrderHom v : ℕ) : ℝ))).symm }
  refine (HigherCat.HomotopyClass.mk_eq_of_homotopy
    (⟨{ h := H
        h₀ := ?_
        h₁ := ?_
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }⟩ : Nonempty (SSet.Homotopy (𝟙 A) φ)).some).symm
  · ext L p
    exact hzero L p
      (fun v => (((SSet.stdSimplex.objEquiv (SSet.ι₀.app L p).2).toOrderHom v : ℕ) : ℝ))
      fun v => Nat.cast_zero
  · ext L p
    exact hone L p
      (fun v => (((SSet.stdSimplex.objEquiv (SSet.ι₁.app L p).2).toOrderHom v : ℕ) : ℝ))
      fun v => Nat.cast_one

/-- An n-uple simplicial space is essentially constant behind an index `0` when every
endomorphism of a level with index `0` in a direction, fixing the earlier directions, acts as
the identity up to homotopy. -/
theorem isEssentiallyConstant_freeze_of_homotopic (Y : HigherCat.NUpleSimplicialSpace.{0} d)
    (h : ∀ (x : Fin d → SimplexCategory) (i : Fin d), (x i).len = 0 →
      ∀ g : x ⟶ x, (∀ j, j < i → g j = 𝟙 (x j)) →
        HigherCat.HomotopyClass.mk (Y.map g.op) = HigherCat.HomotopyClass.mk (𝟙 (Y.obj (op x))))
    (i : Fin d) (k : Fin d → SimplexCategory) :
    HigherCat.IsEssentiallyConstant ((HigherCat.freezeFunctor i k).op ⋙ Y) := by
  intro y
  let F := HigherCat.freezeFunctor i k
  let v : HigherCat.zeroIndex d ⟶ y := fun j => SimplexCategory.const ⦋0⦌ (y j) 0
  have hv : v ≫ HigherCat.toZero y = 𝟙 _ := funext fun _ => Subsingleton.elim _ _
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (Y.map (F.map v).op) ?_ ?_
  · change HigherCat.HomotopyClass.mk
      (Y.map (F.map (HigherCat.toZero y)).op ≫ Y.map (F.map v).op) = _
    rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, hv, CategoryTheory.Functor.map_id, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  · change HigherCat.HomotopyClass.mk
      (Y.map (F.map v).op ≫ Y.map (F.map (HigherCat.toZero y)).op) = _
    rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp]
    refine h (F.obj y) i ?_ _ fun j hj => ?_
    · simp [F, HigherCat.freezeFunctor]
    · simp only [F, HigherCat.freezeFunctor, Functor.pi'_map]
      have h := Functor.congr_hom (if_pos hj : (if j < i then
        (Functor.const (Fin d → SimplexCategory)).obj (k j) else if j = i then
          (Functor.const _).obj ⦋0⦌ else Pi.eval (fun _ => SimplexCategory) j) = _)
        (HigherCat.toZero y ≫ v)
      rw [h]
      simp
      rfl

end CobordismSingularities.Constancy
