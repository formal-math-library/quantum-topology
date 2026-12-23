/-
The associator and the unitors of a bicategory of bordisms, forwarded to the bordism bicategory.
-/
import Canon.Lemmas.Bordism.CircleCellsModels
import Canon.Lemmas.Bordism.Oriented.UnitorFibres
import Canon.Lemmas.BordismPresentation.Signature.Forget.Calculus

/-!
# Associators and unitors, forwarded

The associator of a bicategory of bordisms has the class of the map which commutes with the
inclusions of the three pieces, and its unitors have the classes of squeezes along collar lines.
Hence they are forwarded to the associator and to the unitors of `BordismB.BordismBicat m`.

## Main results

* `BordismB.MonoidalCells.Forwards.associator`, `leftUnitor`, `rightUnitor`.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory Set Function

noncomputable section

namespace BordismB

namespace MonoidalCells

open TwoBordism (Class)
open Oriented Oriented.CobBicat

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂) {a b c d : M.carrier}
  {X Y Z W : (BordismBicat m).carrier} {hx : obj a = X} {hy : obj b = Y} {hz : obj c = Z}
  {hw : obj d = W}

include K

/-- The associator is read as the associator, through the comparisons of composites. -/
theorem forget_associator (hx : obj a = X) (hy : obj b = Y) (hz : obj c = Z) (hw : obj d = W)
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    K.forget hx hw (α_ f g h).hom ≫ (K.compIso hx hy hw f (g ≫ h)).hom ≫
        K.bord hx hy f ◁ (K.compIso hy hz hw g h).hom =
      (K.compIso hx hz hw (f ≫ g) h).hom ≫ ((K.compIso hx hy hz f g).hom ▷ K.bord hz hw h) ≫
        (α_ (K.bord hx hy f) (K.bord hy hz g) (K.bord hz hw h)).hom := by
  subst hx hy hz hw
  obtain ⟨Θ, hΘ, h₁, h₂, h₃⟩ := K.associator f g h
  obtain ⟨P, hP, hc⟩ := hΘ.exists_eq_ofDiffeo
  change Class.vcomp (hom₂ (α_ f g h).hom) (Class.vcomp (Class.ofDiffeo (K.compDiffeo f (g ≫ h)))
      (Class.hglue (Class.id (hom f)) (Class.ofDiffeo (K.compDiffeo g h)))) =
    Class.vcomp (Class.ofDiffeo (K.compDiffeo (f ≫ g) h))
      (Class.vcomp (Class.hglue (Class.ofDiffeo (K.compDiffeo f g)) (Class.id (hom h)))
        (Class.ofDiffeo (assocDiffeo (hom f) (hom g) (hom h))))
  rw [hc, ← Class.ofDiffeo_refl, ← Class.ofDiffeo_refl, Class.hglue_ofDiffeo,
    Class.hglue_ofDiffeo]
  simp only [Class.vcomp_ofDiffeo]
  refine congrArg Class.ofDiffeo ((K.isGluing (f ≫ g) h).collarDiffeo_ext (fun p => ?_)
    fun r => ?_)
  · rcases (K.isGluing f g).exists_eq p with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · simp [hP, h₁, compDiffeo_inl]
    · simp [hP, h₂, compDiffeo_inl, compDiffeo_inr]
  · simp [hP, h₃, compDiffeo_inr]

/-- The associator is forwarded to the associator. -/
theorem Forwards.associator {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {f' : X ⟶ Y} {g' : Y ⟶ Z}
    {h' : Z ⟶ W} (i : K.bord hx hy f ≅ f') (j : K.bord hy hz g ≅ g')
    (k : K.bord hz hw h ≅ h') :
    K.Forwards hx hw (K.compCmp (K.compCmp i j) k) (K.compCmp i (K.compCmp j k)) (α_ f g h).hom
      (α_ f' g' h').hom := by
  unfold Forwards
  simp only [compCmp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeft_comp,
    Category.assoc, comp_whiskerRight]
  rw [← whisker_exchange_assoc, reassoc_of% K.forget_associator hx hy hz hw f g h]
  bicategory

omit K in
/-- Two squeezes of a glued cylinder into the incoming collar have one class. -/
private theorem ofDiffeo_eq_of_inSqueezes {M₀ N₀ : ClosedOrientedManifold m}
    {C : BordismB M₀ M₀} {S T : BordismB M₀ N₀} {i : S.carrier → T.carrier}
    {j : C.carrier → T.carrier} (hT : IsGluing C S T j i)
    (hC : Dense (range C.inCollar ∪ range C.outCollar)) (p p' : CollarDiffeo T S) {r r' : ℝ}
    (hp : ∀ t x, (∃ t', p (j (C.inCollar (t, x))) = S.inCollar (t', x)) ∧
      (∃ t', p (j (C.outCollar (t, x))) = S.inCollar (t', x)) ∧
      ∃ t', p (i (S.inCollar (t, x))) = S.inCollar (t', x))
    (hp' : ∀ t x, (∃ t', p' (j (C.inCollar (t, x))) = S.inCollar (t', x)) ∧
      (∃ t', p' (j (C.outCollar (t, x))) = S.inCollar (t', x)) ∧
      ∃ t', p' (i (S.inCollar (t, x))) = S.inCollar (t', x))
    (hf : ∀ w, w ∉ S.inCollar '' {q | q.1.1 0 < r} → p (i w) = w)
    (hf' : ∀ w, w ∉ S.inCollar '' {q | q.1.1 0 < r'} → p' (i w) = w) :
    Class.ofDiffeo p' = Class.ofDiffeo p := by
  have h := exists_fibres_of_squeezes (f := S.inCollar) S.isOpenEmbedding_inCollar (i := i)
    (j := j) hT.continuous_left (by rw [union_comm]; exact hT.range_union) hC
    p.toDiffeomorph.toEquiv p'.toDiffeomorph.toEquiv p.toDiffeomorph.continuous
    p'.toDiffeomorph.continuous (T := r) (T' := r')
    (by
      rintro k (⟨⟨t, x⟩, rfl⟩ | ⟨⟨t, x⟩, rfl⟩)
      · exact ⟨x, (hp t x).1, (hp' t x).1⟩
      · exact ⟨x, (hp t x).2.1, (hp' t x).2.1⟩)
    (fun t x => (hp t x).2.2) hf (fun t x => (hp' t x).2.2) hf'
  exact Class.ofDiffeo_eq_of_inFibres p p' h.1 h.2

omit K in
/-- Two squeezes of a glued cylinder into the outgoing collar have one class. -/
private theorem ofDiffeo_eq_of_outSqueezes {M₀ N₀ : ClosedOrientedManifold m}
    {C : BordismB N₀ N₀} {S T : BordismB M₀ N₀} {i : S.carrier → T.carrier}
    {j : C.carrier → T.carrier} (hT : IsGluing S C T i j)
    (hC : Dense (range C.inCollar ∪ range C.outCollar)) (p p' : CollarDiffeo T S) {r r' : ℝ}
    (hp : ∀ t y, (∃ t', p (i (S.outCollar (t, y))) = S.outCollar (t', y)) ∧
      (∃ t', p (j (C.inCollar (t, y))) = S.outCollar (t', y)) ∧
      ∃ t', p (j (C.outCollar (t, y))) = S.outCollar (t', y))
    (hp' : ∀ t y, (∃ t', p' (i (S.outCollar (t, y))) = S.outCollar (t', y)) ∧
      (∃ t', p' (j (C.inCollar (t, y))) = S.outCollar (t', y)) ∧
      ∃ t', p' (j (C.outCollar (t, y))) = S.outCollar (t', y))
    (hf : ∀ w, w ∉ S.outCollar '' {q | q.1.1 0 < r} → p (i w) = w)
    (hf' : ∀ w, w ∉ S.outCollar '' {q | q.1.1 0 < r'} → p' (i w) = w) :
    Class.ofDiffeo p' = Class.ofDiffeo p := by
  have h := exists_fibres_of_squeezes (f := S.outCollar) S.isOpenEmbedding_outCollar (i := i)
    (j := j) hT.continuous_right hT.range_union hC
    p.toDiffeomorph.toEquiv p'.toDiffeomorph.toEquiv p.toDiffeomorph.continuous
    p'.toDiffeomorph.continuous (T := r) (T' := r')
    (by
      rintro k (⟨⟨t, x⟩, rfl⟩ | ⟨⟨t, x⟩, rfl⟩)
      · exact ⟨x, (hp t x).2.1, (hp' t x).2.1⟩
      · exact ⟨x, (hp t x).2.2, (hp' t x).2.2⟩)
    (fun t x => (hp t x).1) hf (fun t x => (hp' t x).1) hf'
  exact Class.ofDiffeo_eq_of_outFibres p p' h.1 h.2

/-- The collar of a point of the middle of an identity is read as that of the cylinder. -/
theorem idDiffeo_collars (a : M.carrier) :
    (∀ q, K.idDiffeo a ((hom (𝟙 a)).inCollar q) = (cylinder (obj a)).inCollar q) ∧
      ∀ q, K.idDiffeo a ((hom (𝟙 a)).outCollar q) = (cylinder (obj a)).outCollar q :=
  (K.exists_idDiffeo a).choose_spec

/-- The collars of an identity are dense. -/
theorem dense_range_collars_id (a : M.carrier) :
    Dense (range (hom (𝟙 a)).inCollar ∪ range (hom (𝟙 a)).outCollar) := by
  obtain ⟨k, hk⟩ := K.hom_id a
  exact dense_range_collars_of_chart k hk.2.1 hk.2.2

/-- The left unitor is read as the left unitor, through the comparisons. -/
theorem forget_leftUnitor (hx : obj a = X) (hy : obj b = Y) (f : a ⟶ b) :
    K.forget hx hy (λ_ f).hom =
      (K.compIso hx hx hy (𝟙 a) f).hom ≫ ((K.idIso hx).hom ▷ K.bord hx hy f) ≫
        (λ_ (K.bord hx hy f)).hom := by
  subst hx hy
  obtain ⟨Θ, hΘ, ⟨ε, -, hfix⟩, hline⟩ := K.leftUnitor f
  obtain ⟨P, hP, hc⟩ := hΘ.exists_eq_ofDiffeo
  change hom₂ (λ_ f).hom = Class.vcomp (Class.ofDiffeo (K.compDiffeo (𝟙 a) f))
    (Class.vcomp (Class.hglue (Class.ofDiffeo (K.idDiffeo a)) (Class.id (hom f)))
      (Class.ofDiffeo (leftUnitDiffeo (hom f) 1 one_pos)))
  rw [hc, ← Class.ofDiffeo_refl, Class.hglue_ofDiffeo]
  simp only [Class.vcomp_ofDiffeo]
  obtain ⟨σ, β, b₁, b₂, b₃⟩ := exists_leftUnitDiffeo_form (M := obj a) (N := obj b) (hom f) one_pos
  have hC : ∀ t x,
      (∃ u, cylinderDiffeomorph (obj a) ((cylinder (obj a)).inCollar (t, x)) = (u, x)) ∧
      ∃ u, cylinderDiffeomorph (obj a) ((cylinder (obj a)).outCollar (t, x)) = (u, x) := fun t x =>
    ⟨⟨_, (congrArg _ ((isProduct_cylinderChart (obj a)).collars_eq.1 (t, x))).trans
        ((cylinderDiffeomorph (obj a)).apply_symm_apply _)⟩,
      ⟨_, (congrArg _ ((isProduct_cylinderChart (obj a)).collars_eq.2 t x)).trans
        ((cylinderDiffeomorph (obj a)).apply_symm_apply _)⟩⟩
  refine ofDiffeo_eq_of_inSqueezes (K.isGluing (𝟙 a) f) (K.dense_range_collars_id a) _ P
    (r := 1) (r' := ε) (fun t x => ⟨?_, ?_, ?_⟩) (fun t x => ?_) (fun w hw => ?_)
    fun w hw => (hP _).trans (hfix w hw)
  · obtain ⟨u, hu⟩ := (hC t x).1
    exact ⟨β u, by simp [compDiffeo_inl, (K.idDiffeo_collars a).1, b₁, hu]⟩
  · obtain ⟨u, hu⟩ := (hC t x).2
    exact ⟨β u, by simp [compDiffeo_inl, (K.idDiffeo_collars a).2, b₁, hu]⟩
  · exact ⟨σ t, by simp [compDiffeo_inr, b₂]⟩
  · simpa only [hP] using hline t x
  · simp [compDiffeo_inr, b₃ w hw]

/-- The left unitor is forwarded to the left unitor. -/
theorem Forwards.leftUnitor {f : a ⟶ b} {f' : X ⟶ Y} (i : K.bord hx hy f ≅ f') :
    K.Forwards hx hy (K.compCmp (K.idIso hx) i) i (λ_ f).hom (λ_ f').hom := by
  unfold Forwards
  simp only [compCmp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [K.forget_leftUnitor hx hy f]
  simp

/-- The right unitor is read as the right unitor, through the comparisons. -/
theorem forget_rightUnitor (hx : obj a = X) (hy : obj b = Y) (f : a ⟶ b) :
    K.forget hx hy (ρ_ f).hom =
      (K.compIso hx hy hy f (𝟙 b)).hom ≫ (K.bord hx hy f ◁ (K.idIso hy).hom) ≫
        (ρ_ (K.bord hx hy f)).hom := by
  subst hx hy
  obtain ⟨Θ, hΘ, ⟨ε, -, hfix⟩, hline⟩ := K.rightUnitor f
  obtain ⟨P, hP, hc⟩ := hΘ.exists_eq_ofDiffeo
  change hom₂ (ρ_ f).hom = Class.vcomp (Class.ofDiffeo (K.compDiffeo f (𝟙 b)))
    (Class.vcomp (Class.hglue (Class.id (hom f)) (Class.ofDiffeo (K.idDiffeo b)))
      (Class.ofDiffeo (rightUnitDiffeo (hom f) 1 one_pos)))
  rw [hc, ← Class.ofDiffeo_refl, Class.hglue_ofDiffeo]
  simp only [Class.vcomp_ofDiffeo]
  obtain ⟨σ, β, a₁, a₂, a₃⟩ := exists_rightUnitDiffeo_form (M := obj a) (N := obj b) (hom f) one_pos
  have hC : ∀ t x,
      (∃ u, cylinderDiffeomorph (obj b) ((cylinder (obj b)).inCollar (t, x)) = (u, x)) ∧
      ∃ u, cylinderDiffeomorph (obj b) ((cylinder (obj b)).outCollar (t, x)) = (u, x) := fun t x =>
    ⟨⟨_, (congrArg _ ((isProduct_cylinderChart (obj b)).collars_eq.1 (t, x))).trans
        ((cylinderDiffeomorph (obj b)).apply_symm_apply _)⟩,
      ⟨_, (congrArg _ ((isProduct_cylinderChart (obj b)).collars_eq.2 t x)).trans
        ((cylinderDiffeomorph (obj b)).apply_symm_apply _)⟩⟩
  refine ofDiffeo_eq_of_outSqueezes (K.isGluing f (𝟙 b)) (K.dense_range_collars_id b) _ P
    (r := 1) (r' := ε) (fun t y => ⟨?_, ?_, ?_⟩) (fun t y => ?_) (fun w hw => ?_)
    fun w hw => (hP _).trans (hfix w hw)
  · exact ⟨σ t, by simp [compDiffeo_inl, a₂]⟩
  · obtain ⟨u, hu⟩ := (hC t y).1
    exact ⟨β u, by simp [compDiffeo_inr, (K.idDiffeo_collars b).1, a₁, hu]⟩
  · obtain ⟨u, hu⟩ := (hC t y).2
    exact ⟨β u, by simp [compDiffeo_inr, (K.idDiffeo_collars b).2, a₁, hu]⟩
  · simpa only [hP] using hline t y
  · simp [compDiffeo_inl, a₃ w hw]

/-- The right unitor is forwarded to the right unitor. -/
theorem Forwards.rightUnitor {f : a ⟶ b} {f' : X ⟶ Y} (i : K.bord hx hy f ≅ f') :
    K.Forwards hx hy (K.compCmp i (K.idIso hy)) i (ρ_ f).hom (ρ_ f').hom := by
  unfold Forwards
  simp only [compCmp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [K.forget_rightUnitor hx hy f, Category.assoc, Category.assoc, ← whisker_exchange_assoc]
  simp

end MonoidalCells

end BordismB
