import Canon.AlgebraicTopology.Spectrum.AndersonDual.RealStructure

/-!
# Tests for homotopy pullbacks of prespectra

The points of a homotopy pullback are pairs of points with a path between their images, its two
projections are maps of prespectra whose composites to the target are homotopic, and it is
universal among such squares; along an identity it is levelwise homotopy equivalent to the
source, and over a point it is the product.
-/

universe u

noncomputable section

namespace AndersonDualRealStructureSanity

open CategoryTheory unitInterval Prespectrum

/-- Characterisation: a point of the homotopy pullback is `(x, y, γ)`, `γ` a path `f x ⇝ g y`. -/
theorem homotopyPullback_space_equiv {X Y Z : Prespectrum.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) (n : ℕ) :
    Nonempty ((homotopyPullback f g).space n ≃
      Σ xy : X.space n × Y.space n, Path (f.app n xy.1) (g.app n xy.2)) :=
  ⟨{ toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2.1, p.2.2⟩⟩
     invFun := fun q => ⟨(q.1, q.2.toContinuousMap), q.2.source, q.2.target⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- The projection `(x, z, γ) ↦ x` of the homotopy pullback of `X → Z ← Z`. -/
def pullbackIdProj {X Z : Prespectrum.{u}} (f : X ⟶ Z) (n : ℕ) :
    C((homotopyPullback f (𝟙 Z)).space n, X.space n) :=
  ⟨fun p => p.1.1.1, continuous_fst.comp (continuous_fst.comp continuous_subtype_val)⟩

/-- The section `x ↦ (x, f x, const)` of `pullbackIdProj`. -/
def pullbackIdSection {X Z : Prespectrum.{u}} (f : X ⟶ Z) (n : ℕ) :
    C(X.space n, (homotopyPullback f (𝟙 Z)).space n) :=
  ⟨fun x => ⟨((x, f.app n x), ContinuousMap.const _ (f.app n x)), rfl, rfl⟩,
    ((continuous_id.prodMk (f.app n).continuous).prodMk
      (ContinuousMap.continuous_const'.comp (f.app n).continuous)).subtype_mk _⟩

/-- Shrinking the path, `(t, (x, z, γ)) ↦ (x, γ t, γ(t · −))`. -/
def pullbackIdContraction {X Z : Prespectrum.{u}} (f : X ⟶ Z) (n : ℕ) :
    ContinuousMap.Homotopy ((pullbackIdSection f n).comp (pullbackIdProj f n))
      (ContinuousMap.id _) where
  toFun q := ⟨((q.2.1.1.1, q.2.1.2 q.1),
      ⟨fun s => q.2.1.2 (q.1 * s), q.2.1.2.continuous.comp (continuous_const.mul continuous_id)⟩),
    show q.2.1.2 (q.1 * 0) = _ by rw [mul_zero]; exact q.2.2.1,
    show q.2.1.2 (q.1 * 1) = _ by rw [mul_one]; rfl⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hγ : Continuous fun q : I × (homotopyPullback f (𝟙 Z)).space n => q.2.1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    refine (((continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp
      continuous_snd))).prodMk (continuous_eval.comp (hγ.prodMk continuous_fst))).prodMk ?_)
    exact ContinuousMap.continuous_of_continuous_uncurry _ <| continuous_eval.comp
      ((hγ.comp continuous_fst).prodMk ((continuous_fst.comp continuous_fst).mul continuous_snd))
  map_zero_left p := Subtype.ext <| Prod.ext (Prod.ext rfl p.2.1) <|
    ContinuousMap.ext fun s => show p.1.2 (0 * s) = f.app n p.1.1.1 by rw [zero_mul]; exact p.2.1
  map_one_left p := Subtype.ext <| Prod.ext (Prod.ext rfl p.2.2) <|
    ContinuousMap.ext fun s => show p.1.2 (1 * s) = p.1.2 s by rw [one_mul]

/-- Degenerate: along an identity leg, `homotopyPullback f (𝟙 Z) → X` is levelwise a homotopy
equivalence (the pullback of `f` along `𝟙 Z` is `X`). -/
theorem homotopyPullback_id_homotopyEquiv {X Z : Prespectrum.{u}} (f : X ⟶ Z) (n : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv ((homotopyPullback f (𝟙 Z)).space n) (X.space n),
      ∀ p, e.toFun p = p.1.1.1 :=
  ⟨⟨pullbackIdProj f n, pullbackIdSection f n, ⟨pullbackIdContraction f n⟩,
    ContinuousMap.Homotopic.refl _⟩, fun _ => rfl⟩

/-- Characterisation: over a levelwise-point `Z` the homotopy pullback is the product. -/
theorem homotopyPullback_equiv_prod {X Y Z : Prespectrum.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) (n : ℕ)
    (h : Subsingleton (Z.space n)) :
    Nonempty ((homotopyPullback f g).space n ≃ X.space n × Y.space n) :=
  ⟨{ toFun := fun p => p.1.1
     invFun := fun xy => ⟨(xy, ContinuousMap.const _ (Z.base n)), h.elim _ _, h.elim _ _⟩
     left_inv := fun _ => Subtype.ext <| Prod.ext rfl <| ContinuousMap.ext fun _ => h.elim _ _
     right_inv := fun _ => rfl }⟩

/-- The projection of the homotopy pullback to `X`, `(x, y, γ) ↦ x`, is a map of prespectra: it
commutes with the structure maps. -/
theorem exists_homotopyPullback_fst {X Y Z : Prespectrum.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ p : homotopyPullback f g ⟶ X, ∀ n q, p.app n q = q.1.1.1 :=
  ⟨⟨fun _ => ⟨fun q => q.1.1.1, continuous_fst.comp (continuous_fst.comp continuous_subtype_val)⟩,
    fun _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩

/-- The projection of the homotopy pullback to `Y`, `(x, y, γ) ↦ y`, is a map of prespectra. -/
theorem exists_homotopyPullback_snd {X Y Z : Prespectrum.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ p : homotopyPullback f g ⟶ Y, ∀ n q, p.app n q = q.1.1.2 :=
  ⟨⟨fun _ => ⟨fun q => q.1.1.2, continuous_snd.comp (continuous_fst.comp continuous_subtype_val)⟩,
    fun _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩

/-- The square of the homotopy pullback commutes up to homotopy: evaluating the path,
`(t, (x, y, γ)) ↦ γ t`, is levelwise a homotopy from `f x` to `g y`, it fixes the base points, and
it commutes with the structure maps, so it is a homotopy of maps of prespectra. -/
theorem exists_homotopyPullback_homotopy {X Y Z : Prespectrum.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ H : ∀ n, C(I × (homotopyPullback f g).space n, Z.space n),
      (∀ n t q, H n (t, q) = q.1.2 t) ∧ (∀ n q, H n (0, q) = f.app n q.1.1.1) ∧
      (∀ n q, H n (1, q) = g.app n q.1.1.2) ∧
      (∀ n t, H n (t, (homotopyPullback f g).base n) = Z.base n) ∧
      ∀ n s t q, H (n + 1) (t, (homotopyPullback f g).structMap n (s, q)) =
        Z.structMap n (s, H n (t, q)) :=
  ⟨fun _ => ⟨fun r => r.2.1.2 r.1, continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)⟩,
    fun _ _ _ => rfl, fun _ q => q.2.1, fun _ q => q.2.2, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- The universal property of the homotopy pullback: maps of prespectra `W → X`, `W → Y` with a
homotopy of maps of prespectra between the two composites to `Z` factor through it in exactly one
way, the homotopy giving the paths. -/
theorem existsUnique_homotopyPullback_lift {W X Y Z : Prespectrum.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (a : W ⟶ X) (b : W ⟶ Y) (H : ∀ n, C(I × W.space n, Z.space n))
    (h0 : ∀ n w, H n (0, w) = f.app n (a.app n w)) (h1 : ∀ n w, H n (1, w) = g.app n (b.app n w))
    (hbase : ∀ n t, H n (t, W.base n) = Z.base n)
    (hstruct : ∀ n s t w, H (n + 1) (t, W.structMap n (s, w)) = Z.structMap n (s, H n (t, w))) :
    ∃! l : W ⟶ homotopyPullback f g, ∀ n w, (l.app n w).1.1.1 = a.app n w ∧
      (l.app n w).1.1.2 = b.app n w ∧ ∀ t, (l.app n w).1.2 t = H n (t, w) := by
  refine ⟨⟨fun n => ⟨fun w => ⟨((a.app n w, b.app n w),
      ((H n).comp ContinuousMap.prodSwap).curry w), h0 n w, h1 n w⟩,
      (((a.app n).continuous.prodMk (b.app n).continuous).prodMk
        ((H n).comp ContinuousMap.prodSwap).curry.continuous).subtype_mk _⟩, fun n => ?_,
      fun n s w => ?_⟩, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩, fun l hl => ?_⟩
  · exact Subtype.ext <| Prod.ext (Prod.ext (a.app_base n) (b.app_base n)) <|
      ContinuousMap.ext fun t => hbase n t
  · exact Subtype.ext <| Prod.ext (Prod.ext (a.app_structMap n s w) (b.app_structMap n s w)) <|
      ContinuousMap.ext fun t => hstruct n s t w
  · refine Prespectrum.Hom.ext (funext fun n => ContinuousMap.ext fun w => Subtype.ext <|
      Prod.ext (Prod.ext (hl n w).1 (hl n w).2.1) <| ContinuousMap.ext fun t => (hl n w).2.2 t)

end AndersonDualRealStructureSanity
