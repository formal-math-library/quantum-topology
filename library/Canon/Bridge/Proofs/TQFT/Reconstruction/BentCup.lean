/-
The bent cylinder through a reflection: a cup of a closed oriented manifold with itself.
-/
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.BentCylinder
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Basic
import Canon.Other.Proofs.TQFT.BordismReversal

/-!
# The cup of a manifold with a reflection

An orientation reversing involution `r` of a closed oriented manifold `S` turns the bent cylinder
on `S` into a filling of two copies of `S`.  It is symmetric in the two copies, its zigzag with
its reverse is the cylinder, and glued to its reverse it is the product of `S` with the circle.

## Main definitions

* `Canon.Bordism.cupBordism`: the bent cylinder through the reflection.

## Main results

* `Canon.Bordism.isEquivalent_cupBordism_postcomp_sumComm`: the symmetry.
* `Canon.Bordism.isEquivalent_zigzag_cupBordism`: the zigzag.
* `Canon.Bordism.nonempty_homeomorph_cupBordism_comp_reverse`: the loop.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Bordism

variable {d : ℕ} {X Y Z : ClosedOrientedManifold d}

/-- Two maps of the pieces of a composite that fit together along the common boundary to a
bijection, locally diffeomorphic everywhere, orientation preserving off the seam and equal to the
collars at the two ends, make the composite equivalent to their target. -/
theorem isEquivalent_comp_of_desc (W : Bordism X Y) (W' : Bordism Y Z) (V : Bordism X Z)
    {f : W.carrier → V.carrier} {g : W'.carrier → V.carrier}
    (h₀ : ∀ y, f (W.outCollar (y, 0)) = g (W'.inCollar (y, 0)))
    (hf : ∀ w ∈ (W.gluing W').away₁,
      IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ f w ∧
        PreservesOrientationAt W.orientation V.orientation f w)
    (hg : ∀ w ∈ (W.gluing W').away₂,
      IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ g w ∧
        PreservesOrientationAt W'.orientation V.orientation g w)
    (hs : ∀ y, IsLocalDiffeomorphAt ((𝓡 d).prod 𝓘(ℝ)) (collarModel d) ∞
      ((W.gluing W').desc f g h₀ ∘ (W.gluing W').seam) (y, 0))
    (hb : Bijective ((W.gluing W').desc f g h₀))
    (hin : ∀ x, f ∘ W.inCollar =ᶠ[𝓝 (x, 0)] V.inCollar)
    (hout : ∀ z, g ∘ W'.outCollar =ᶠ[𝓝 (z, 0)] V.outCollar) :
    IsEquivalent (W.comp W') V := by
  set G := W.gluing W'
  have hld : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ (G.desc f g h₀) := fun q => by
    rcases G.exists_away_or_zero q with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨y, rfl⟩
    · exact (G.isLocalDiffeomorphAt_inl hw).of_comp_right (hf w hw).1
    · exact (G.isLocalDiffeomorphAt_inr hw).of_comp_right (hg w hw).1
    · exact (G.isLocalDiffeomorph_seam (y, 0)).of_comp_right (hs y)
  exact ⟨hld.diffeomorphOfBijective hb,
    G.isOrientationPreserving_of_away (hc₁ := W.isOrientationPreserving_gluing₁ W')
      (hc₂ := W.isOrientationReversing_gluing₂ W') hld
      (fun w hw => (hf w hw).2) (fun w hw => (hg w hw).2), hin, hout⟩

/-- The first piece of a composite keeps its orientation away from the seam. -/
theorem preservesOrientationAt_comp_inl (W : Bordism X Y) (W' : Bordism Y Z) {w : W.carrier}
    (hw : w ∈ (W.gluing W').away₁) :
    PreservesOrientationAt W.orientation (W.comp W').orientation (W.gluing W').inl w :=
  (W.gluing W').preservesOrientationAt_inl (hc₁ := W.isOrientationPreserving_gluing₁ W')
    (hc₂ := W.isOrientationReversing_gluing₂ W') hw

/-- The second piece of a composite keeps its orientation away from the seam. -/
theorem preservesOrientationAt_comp_inr (W : Bordism X Y) (W' : Bordism Y Z) {w : W'.carrier}
    (hw : w ∈ (W.gluing W').away₂) :
    PreservesOrientationAt W'.orientation (W.comp W').orientation (W.gluing W').inr w :=
  (W.gluing W').preservesOrientationAt_inr (hc₁ := W.isOrientationPreserving_gluing₁ W')
    (hc₂ := W.isOrientationReversing_gluing₂ W') hw

variable {X' Y' : ClosedOrientedManifold d} {A : Bordism X Y} {B : Bordism X' Y'} {V : Type*}
  [TopologicalSpace V] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) V]
  [IsManifold (collarModel d) ∞ V] {o : ManifoldOrientation (collarModel d) V}
  {F : A.carrier ⊕ B.carrier → V}

/-- On the first summand of a disjoint union orientations are those of that summand. -/
theorem preservesOrientationAt_sum_inl {a : A.carrier}
    (hF : IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ F (Sum.inl a))
    (h : PreservesOrientationAt A.orientation o (F ∘ Sum.inl) a) :
    PreservesOrientationAt (A.orientation.sum B.orientation) o F (Sum.inl a) :=
  PreservesOrientationAt.of_comp_right (f := Sum.inl)
    (A.orientation.isOrientationPreserving_inl B.orientation a) h
    (hF.mdifferentiableAt (by simp)) (mdifferentiableAt_inl a)

/-- On the second summand of a disjoint union orientations are those of that summand. -/
theorem preservesOrientationAt_sum_inr {b : B.carrier}
    (hF : IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ F (Sum.inr b))
    (h : PreservesOrientationAt B.orientation o (F ∘ Sum.inr) b) :
    PreservesOrientationAt (A.orientation.sum B.orientation) o F (Sum.inr b) :=
  PreservesOrientationAt.of_comp_right (f := Sum.inr)
    (A.orientation.isOrientationPreserving_inr B.orientation b) h
    (hF.mdifferentiableAt (by simp)) (mdifferentiableAt_inr b)

variable (S : ClosedOrientedManifold d) (r : S.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S.carrier)
  (hr : IsOrientationPreserving S.reverse.orientation S.orientation r)

/-- The bent cylinder through a reflection, a filling of two copies of the manifold. -/
def cupBordism : Bordism (ClosedOrientedManifold.empty d) (S.disjointUnion S) :=
  (bentCylinder S).postcomp (r.sumCongr (Diffeomorph.refl (𝓡 d) S.carrier ∞))
    (hr.sumMap (isOrientationPreserving_id S.orientation) (r.mdifferentiable (by simp))
      mdifferentiable_id)

/-- The identity cylinder. -/
abbrev idCylinder : Bordism S S :=
  cylinder (Diffeomorph.refl (𝓡 d) S.carrier ∞) (isOrientationPreserving_id S.orientation)

variable {S r}

include hr in
/-- Reflecting the cylinder in both factors preserves its orientation. -/
theorem isOrientationPreserving_prodMap_flip :
    IsOrientationPreserving S.cylinderOrientation S.cylinderOrientation
      (Prod.map r Manifold.intervalFlip) := by
  have e : S.orientation.prod (ManifoldOrientation.Icc 0 1) =
      S.reverse.orientation.prod (-ManifoldOrientation.Icc 0 1) := by
    have e' : S.reverse.orientation.prod (ManifoldOrientation.Icc 0 1) =
        -(S.orientation.prod (ManifoldOrientation.Icc 0 1)) :=
      ManifoldOrientation.ext (funext fun p => prodOrientation_neg_left _ _)
    rw [← ManifoldOrientation.neg_prod_right, e', neg_neg]
  show IsOrientationPreserving (S.orientation.prod (ManifoldOrientation.Icc 0 1)) _ _
  rw [e]
  have hflip : IsOrientationPreserving (-ManifoldOrientation.Icc 0 1) (ManifoldOrientation.Icc 0 1)
      Manifold.intervalFlip := isOrientationPreserving_neg_neg_iff.1 (by
    rw [neg_neg]
    exact isOrientationReversing_intervalFlip)
  exact hr.prodMap hflip (r.mdifferentiable (by simp))
    (Manifold.intervalFlip.mdifferentiable (by simp))

include hr in
/-- Reflecting the manifold reverses the orientation of its cylinder. -/
theorem isOrientationPreserving_prodMap_id :
    IsOrientationPreserving (-S.cylinderOrientation) S.cylinderOrientation
      (Prod.map r (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)) := by
  have e : -S.cylinderOrientation = S.reverse.orientation.prod (ManifoldOrientation.Icc 0 1) :=
    ManifoldOrientation.ext (funext fun p => (prodOrientation_neg_left _ _).symm)
  rw [e]
  exact hr.prodMap (isOrientationPreserving_id _) (r.mdifferentiable (by simp)) mdifferentiable_id

/-- The cup is symmetric in its two copies: turn the cylinder over and reflect it. -/
theorem isEquivalent_cupBordism_postcomp_sumComm (hinv : ∀ x, r (r x) = x)
    (h : IsOrientationPreserving (S.disjointUnion S).orientation (S.disjointUnion S).orientation
      (Diffeomorph.sumComm (𝓡 d) S.carrier ∞ S.carrier)) :
    IsEquivalent ((cupBordism S r hr).postcomp _ h) (cupBordism S r hr) := by
  have hrs : ∀ x, r.symm x = r x := fun x => r.symm_apply_eq.2 (hinv x).symm
  refine ⟨r.prodCongr Manifold.intervalFlip, isOrientationPreserving_prodMap_flip hr,
    fun x => isEmptyElim x, fun y => .of_forall ?_⟩
  rintro ⟨x | x, t⟩
  · exact Prod.ext (hrs x).symm (Manifold.intervalFlip_intervalFlip _)
  · exact Prod.ext ((congrArg r (hrs x)).trans (hinv x)) rfl

/-- **The zigzag of the cup.**  The cylinder beside the cup, glued along three copies of the
manifold to the reversed cup beside the cylinder, is four cylinders in a row. -/
theorem isEquivalent_zigzag_cupBordism (hinv : ∀ x, r (r x) = x)
    (hρ : IsOrientationPreserving S.orientation
      (S.disjointUnion (ClosedOrientedManifold.empty d)).orientation
      (Diffeomorph.sumEmpty (𝓡 d) S.carrier ∞
        (M' := (ClosedOrientedManifold.empty d).carrier)).symm)
    (hα : IsOrientationPreserving (S.disjointUnion (S.disjointUnion S)).orientation
      ((S.disjointUnion S).disjointUnion S).orientation
      (Diffeomorph.sumAssoc (𝓡 d) S.carrier ∞ S.carrier S.carrier).symm)
    (hl : IsOrientationPreserving ((ClosedOrientedManifold.empty d).disjointUnion S).orientation
      S.orientation
      ((Diffeomorph.sumComm (𝓡 d) (ClosedOrientedManifold.empty d).carrier ∞ S.carrier).trans
        (Diffeomorph.sumEmpty (𝓡 d) S.carrier ∞))) :
    IsEquivalent
      (((((idCylinder S).sum (cupBordism S r hr)).precomp _ hρ).postcomp _ hα).comp
        (((cupBordism S r hr).reverse.sum (idCylinder S)).postcomp _ hl))
      (((idCylinder S).comp (idCylinder S)).comp ((idCylinder S).comp (idCylinder S))) := by
  set K := (idCylinder S).comp (idCylinder S)
  set W₁ := (((idCylinder S).sum (cupBordism S r hr)).precomp _ hρ).postcomp _ hα
  set W₂ := ((cupBordism S r hr).reverse.sum (idCylinder S)).postcomp _ hl
  let G₀ := (idCylinder S).gluing (idCylinder S)
  let G := K.gluing K
  let Gw := W₁.gluing W₂
  let rI : (cupBordism S r hr).reverse.carrier → (idCylinder S).carrier := Prod.map r id
  have hrs : ∀ x, r.symm x = r x := fun x => r.symm_apply_eq.2 (hinv x).symm
  -- the four pieces in a row
  have hA : ∀ w : S.carrier × Icc (0 : ℝ) 1, w ∈ G₀.away₁ →
      G₀.inl w ∈ G.away₁ := fun w hw => by
    rintro ⟨y, hy⟩
    exact G₀.inl_ne_inr hw hy.symm
  have hB : ∀ w : S.carrier × Icc (0 : ℝ) 1, w ∈ G₀.away₂ →
      G₀.inr w ∈ G.away₂ := fun w hw => by
    rintro ⟨y, hy⟩
    exact G₀.inr_ne_inl hw hy.symm
  have hP : ∀ w : S.carrier × Icc (0 : ℝ) 1, w ∈ G₀.away₁ → w ∈ G₀.away₂ →
      G₀.inr w ∈ G.away₁ ∧ G₀.inl w ∈ G.away₂ := fun w h₁ h₂ =>
    ⟨fun ⟨y, hy⟩ => h₁ ⟨y, G₀.inr_injective hy⟩, fun ⟨y, hy⟩ => h₂ ⟨y, G₀.inl_injective hy⟩⟩
  let f : W₁.carrier → (K.comp K).carrier :=
    Sum.elim (fun a => G.inl (G₀.inl a)) fun c => G.inr (G₀.inl c)
  let g : W₂.carrier → (K.comp K).carrier :=
    Sum.elim (fun c => G.inl (G₀.inr (rI c))) fun b => G.inr (G₀.inr b)
  have h₀ : ∀ y, f (W₁.outCollar (y, 0)) = g (W₂.inCollar (y, 0)) := by
    rintro ((y | y) | y)
    · exact congrArg G.inl ((G₀.inl_collar_zero y).trans (congrArg G₀.inr
        (Prod.ext (r.apply_symm_apply y).symm rfl)))
    · refine (congrArg (fun z => G.inr (G₀.inl (Manifold.cylinderCollarBot S.carrier (z, 0))))
        (hrs y)).trans ?_
      exact (G.inl_collar_zero (r y)).symm
    · exact congrArg G.inr (G₀.inl_collar_zero y)
  -- local diffeomorphisms off the seam
  have hin₁ : ∀ w ∈ Gw.away₁, IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ f w ∧
      PreservesOrientationAt W₁.orientation (K.comp K).orientation f w := by
    rintro (a | c) hw
    · have h₁ : a ∈ G₀.away₁ := fun ⟨y, hy⟩ =>
        hw ⟨Sum.inl (Sum.inl y), congrArg Sum.inl hy⟩
      have hd := (G₀.isLocalDiffeomorphAt_inl h₁).comp _ _
        (G.isLocalDiffeomorphAt_inl (hA a h₁))
      have hf : IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ f (Sum.inl a) :=
        (isLocalDiffeomorph_inl a).of_comp_right hd
      refine ⟨hf, preservesOrientationAt_sum_inl hf ?_⟩
      exact (preservesOrientationAt_comp_inl K K (hA a h₁)).comp
        (preservesOrientationAt_comp_inl (idCylinder S) (idCylinder S) h₁)
        ((G.isLocalDiffeomorphAt_inl (hA a h₁)).mdifferentiableAt (by simp))
        ((G₀.isLocalDiffeomorphAt_inl h₁).mdifferentiableAt (by simp))
    · have h₁ : c ∈ G₀.away₁ := fun ⟨y, hy⟩ => hw ⟨Sum.inr y, congrArg Sum.inr hy⟩
      have h₂ : c ∈ G₀.away₂ := fun ⟨y, hy⟩ => hw ⟨Sum.inl (Sum.inr (r y)), congrArg Sum.inr
        ((congrArg (fun z => Manifold.cylinderCollarBot S.carrier (z, 0))
          (r.symm_apply_apply y)).trans hy)⟩
      have hd := (G₀.isLocalDiffeomorphAt_inl h₁).comp _ _
        (G.isLocalDiffeomorphAt_inr (hP c h₁ h₂).2)
      have hf : IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ f (Sum.inr c) :=
        (isLocalDiffeomorph_inr c).of_comp_right hd
      refine ⟨hf, preservesOrientationAt_sum_inr hf ?_⟩
      exact (preservesOrientationAt_comp_inr K K (hP c h₁ h₂).2).comp
        (preservesOrientationAt_comp_inl (idCylinder S) (idCylinder S) h₁)
        ((G.isLocalDiffeomorphAt_inr (hP c h₁ h₂).2).mdifferentiableAt (by simp))
        ((G₀.isLocalDiffeomorphAt_inl h₁).mdifferentiableAt (by simp))
  have hin₂ : ∀ w ∈ Gw.away₂, IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ g w ∧
      PreservesOrientationAt W₂.orientation (K.comp K).orientation g w := by
    rintro (c | b) hw
    · have h₂ : rI c ∈ G₀.away₂ := fun ⟨y, hy⟩ => hw ⟨Sum.inl (Sum.inl y), congrArg Sum.inl
        (r.injective.prodMap injective_id ((Prod.ext (r.apply_symm_apply y) rfl :
          rI (Manifold.cylinderCollarBot S.carrier (r.symm y, 0)) =
            Manifold.cylinderCollarBot S.carrier (y, 0)).trans hy))⟩
      have h₁ : rI c ∈ G₀.away₁ := fun ⟨y, hy⟩ => hw ⟨Sum.inl (Sum.inr (r.symm y)),
        congrArg Sum.inl (r.injective.prodMap injective_id ((Prod.ext (r.apply_symm_apply y) rfl :
          rI (Manifold.cylinderCollarTop S.carrier (r.symm y, 0)) =
            Manifold.cylinderCollarTop S.carrier (y, 0)).trans hy))⟩
      have hrI : IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ rI c :=
        (r.isLocalDiffeomorph c.1).prodMap
          ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph c.2)
      have hd₀ := (G₀.isLocalDiffeomorphAt_inr h₂).comp _ _
        (G.isLocalDiffeomorphAt_inl (hP _ h₁ h₂).1)
      have hd := hrI.comp _ _ hd₀
      have hg : IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ g (Sum.inl c) :=
        (isLocalDiffeomorph_inl c).of_comp_right hd
      refine ⟨hg, preservesOrientationAt_sum_inl hg ?_⟩
      exact ((preservesOrientationAt_comp_inl K K (hP _ h₁ h₂).1).comp
        (preservesOrientationAt_comp_inr (idCylinder S) (idCylinder S) h₂)
        ((G.isLocalDiffeomorphAt_inl (hP _ h₁ h₂).1).mdifferentiableAt (by simp))
        ((G₀.isLocalDiffeomorphAt_inr h₂).mdifferentiableAt (by simp))).comp
        (isOrientationPreserving_prodMap_id hr c : PreservesOrientationAt
          (cupBordism S r hr).reverse.orientation (idCylinder S).orientation rI c)
        (hd₀.mdifferentiableAt (by simp))
        (hrI.mdifferentiableAt (by simp))
    · have h₂ : b ∈ G₀.away₂ := fun ⟨y, hy⟩ => hw ⟨Sum.inr y, congrArg Sum.inr hy⟩
      have hd := (G₀.isLocalDiffeomorphAt_inr h₂).comp _ _
        (G.isLocalDiffeomorphAt_inr (hB b h₂))
      have hg : IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ g (Sum.inr b) :=
        (isLocalDiffeomorph_inr b).of_comp_right hd
      refine ⟨hg, preservesOrientationAt_sum_inr hg ?_⟩
      exact (preservesOrientationAt_comp_inr K K (hB b h₂)).comp
        (preservesOrientationAt_comp_inr (idCylinder S) (idCylinder S) h₂)
        ((G.isLocalDiffeomorphAt_inr (hB b h₂)).mdifferentiableAt (by simp))
        ((G₀.isLocalDiffeomorphAt_inr h₂).mdifferentiableAt (by simp))
  -- the three seams
  let σ : ((S.carrier ⊕ S.carrier) ⊕ S.carrier) × ℝ → (K.comp K).carrier := fun p =>
    Sum.elim (Sum.elim (fun y => G.inl (G₀.seam (y, p.2))) fun y => G.seam (r y, -p.2))
      (fun y => G.inr (G₀.seam (y, p.2))) p.1
  have hseam : ∀ p, Gw.desc f g h₀ (Gw.seam p) = σ p := by
    rintro ⟨(y | y) | y, s⟩ <;> rcases le_total s 0 with h | h
    · rw [Gw.seam_of_nonpos h]
      exact congrArg G.inl (G₀.seam_of_nonpos (p := (y, s)) h).symm
    · rw [Gw.seam_of_nonneg h]
      refine Eq.trans ?_ (congrArg G.inl (G₀.seam_of_nonneg (p := (y, s)) h).symm)
      exact congrArg (fun v => G.inl (G₀.inr v)) (Prod.ext (r.apply_symm_apply y) rfl)
    · rw [Gw.seam_of_nonpos h]
      refine Eq.trans ?_ (G.seam_of_nonneg (p := (r y, -s)) (neg_nonneg.2 h)).symm
      exact congrArg (fun z => G.inr (G₀.inl (Manifold.cylinderCollarBot S.carrier
        (z, Manifold.halfLineMk (-s))))) (hrs y)
    · rw [Gw.seam_of_nonneg h]
      refine Eq.trans ?_ (G.seam_of_nonpos (p := (r y, -s)) (neg_nonpos.2 h)).symm
      show _ = G.inl (K.outCollar (r y, Manifold.halfLineMk (- -s)))
      rw [neg_neg]
      rfl
    · rw [Gw.seam_of_nonpos h]
      exact congrArg G.inr (G₀.seam_of_nonpos (p := (y, s)) h).symm
    · rw [Gw.seam_of_nonneg h]
      exact congrArg G.inr (G₀.seam_of_nonneg (p := (y, s)) h).symm
  have hs : ∀ p, IsLocalDiffeomorphAt ((𝓡 d).prod 𝓘(ℝ)) (collarModel d) ∞
      (Gw.desc f g h₀ ∘ Gw.seam) (p, 0) := by
    have hid := (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph
    have hseam₁ : ∀ y, G₀.seam (y, 0) ∈ G.away₁ := by
      rintro y ⟨y', hy'⟩
      obtain ⟨z, -, hz⟩ := (G₀.inl_eq_inr_iff (b := (idCylinder S).outCollar (y', 0))).1
        ((G₀.seam_of_nonpos (p := (y, 0)) le_rfl).symm.trans hy'.symm)
      exact disjoint_left.1 (idCylinder S).disjoint_collars ⟨(z, 0), rfl⟩ ⟨(y', 0), hz⟩
    have hseam₂ : ∀ y, G₀.seam (y, 0) ∈ G.away₂ := by
      rintro y ⟨y', hy'⟩
      obtain ⟨z, hz, -⟩ := (G₀.inl_eq_inr_iff (a := (idCylinder S).inCollar (y', 0))).1
        (hy'.trans (G₀.seam_of_nonneg (p := (y, 0)) le_rfl))
      exact disjoint_left.1 (idCylinder S).disjoint_collars ⟨(y', 0), rfl⟩ ⟨(z, 0), hz.symm⟩
    have he : Gw.desc f g h₀ ∘ Gw.seam = σ := funext hseam
    rw [he]
    rintro ((y | y) | y)
    · refine (((isLocalDiffeomorph_inl y).comp _ _ (isLocalDiffeomorph_inl _)).prodMap
        (hid 0)).of_comp_right ?_
      exact (G₀.isLocalDiffeomorph_seam (y, 0)).comp _ _
        (G.isLocalDiffeomorphAt_inl (hseam₁ y))
    · refine (((isLocalDiffeomorph_inr y).comp _ _ (isLocalDiffeomorph_inl _)).prodMap
        (hid 0)).of_comp_right ?_
      exact ((r.isLocalDiffeomorph y).prodMap
        ((ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph (0 : ℝ))).comp _ _
        (G.isLocalDiffeomorph_seam _)
    · refine ((isLocalDiffeomorph_inr y).prodMap (hid 0)).of_comp_right ?_
      exact (G₀.isLocalDiffeomorph_seam (y, 0)).comp _ _
        (G.isLocalDiffeomorphAt_inr (hseam₂ y))
  -- the inverse
  let Ψ : (K.comp K).carrier → Gw.Space := G.desc
    (G₀.desc (fun a => Gw.inl (Sum.inl a)) (fun c => Gw.inr (Sum.inl (rI c))) fun y =>
      (Gw.inl_collar_zero (Sum.inl (Sum.inl y))).trans (congrArg (fun z => Gw.inr (Sum.inl
        (Manifold.cylinderCollarBot S.carrier (z, 0)))) (hrs y)))
    (G₀.desc (fun c => Gw.inl (Sum.inr c)) (fun b => Gw.inr (Sum.inr b)) fun y =>
      Gw.inl_collar_zero (Sum.inr y))
    (fun y => ((congrArg (fun z => Gw.inl (Sum.inr
        (Manifold.cylinderCollarBot S.carrier (z, 0)))) (r.symm_apply_apply y)).symm.trans
      (Gw.inl_collar_zero (Sum.inl (Sum.inr (r y))))).symm)
  have hb : Bijective (Gw.desc f g h₀) := by
    refine bijective_iff_has_inverse.2 ⟨Ψ, fun q => ?_, fun q => ?_⟩
    · rcases Gw.exists_inl_or_inr q with ⟨a | c, rfl⟩ | ⟨c | b, rfl⟩
      · rfl
      · rfl
      · exact congrArg (fun v => Gw.inr (Sum.inl v)) (Prod.ext (hinv c.1) rfl)
      · rfl
    · rcases G.exists_inl_or_inr q with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
        rcases G₀.exists_inl_or_inr k with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · rfl
      · exact congrArg (fun v => G.inl (G₀.inr v)) (Prod.ext (hinv w.1) rfl)
      · rfl
      · rfl
  exact isEquivalent_comp_of_desc W₁ W₂ (K.comp K) h₀ hin₁ hin₂ hs hb
    (fun x => .of_forall fun p => rfl) (fun x => .of_forall fun p => rfl)

/-- **The loop of the cup.**  The cup glued to its reverse is the product with the circle. -/
theorem nonempty_homeomorph_cupBordism_comp_reverse :
    Nonempty (((cupBordism S r hr).comp (cupBordism S r hr).reverse).carrier ≃ₜ
      S.carrier × Circle) := by
  let G := (cupBordism S r hr).gluing (cupBordism S r hr).reverse
  let h : ℝ → S.carrier × Icc (0 : ℝ) 1 → S.carrier × Circle := fun ε w =>
    (w.1, Circle.exp (ε * Real.pi * w.2))
  have hbot : ∀ y, (cupBordism S r hr).outCollar (Sum.inl y, 0) =
      (r.symm y, ⟨0, by norm_num⟩) := fun y => Manifold.cylinderCollarBot_zero (r.symm y)
  have htop : ∀ y, (cupBordism S r hr).outCollar (Sum.inr y, 0) = (y, ⟨1, by norm_num⟩) :=
    fun y => Manifold.cylinderCollarTop_zero y
  have h₀ : ∀ y, h (-1) (G.collar₁ (y, 0)) = h 1 (G.collar₂ (y, 0)) := by
    rintro (y | y)
    · show h (-1) ((cupBordism S r hr).outCollar _) = h 1 ((cupBordism S r hr).outCollar _)
      rw [hbot]
      simp [h]
    · show h (-1) ((cupBordism S r hr).outCollar _) = h 1 ((cupBordism S r hr).outCollar _)
      rw [htop]
      refine Prod.ext rfl (Circle.exp_eq_exp.2 ⟨-1, ?_⟩)
      push_cast
      ring
  have hglue : ∀ a b, h (-1) a = h 1 b → G.inl a = G.inr b := by
    rintro ⟨x, t⟩ ⟨x', u⟩ e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
    have hm' : (t : ℝ) + u = -2 * m := by
      refine mul_left_cancel₀ Real.pi_ne_zero ?_
      linarith
    have hcases : m = 0 ∨ m = -1 := by
      have h1 : (-2 : ℤ) < m := by
        exact_mod_cast (show (-2 : ℝ) < m by linarith [t.2.2, u.2.2])
      have h2 : m < (1 : ℤ) := by
        exact_mod_cast (show (m : ℝ) < 1 by linarith [t.2.1, u.2.1])
      omega
    refine G.inl_eq_inr_iff.2 ?_
    rcases hcases with rfl | rfl <;> push_cast at hm'
    · refine ⟨Sum.inl (r x), ?_, ?_⟩ <;>
        refine Eq.trans ?_ (hbot (r x)).symm <;>
        refine Prod.ext (r.symm_apply_apply x).symm (Subtype.ext ?_)
      · show (t : ℝ) = 0
        linarith [t.2.1, u.2.1]
      · show (u : ℝ) = 0
        linarith [t.2.1, u.2.1]
    · refine ⟨Sum.inr x, ?_, ?_⟩ <;>
        refine Eq.trans ?_ (htop x).symm <;>
        refine Prod.ext rfl (Subtype.ext ?_)
      · show (t : ℝ) = 1
        linarith [t.2.2, u.2.2]
      · show (u : ℝ) = 1
        linarith [t.2.2, u.2.2]
  have hinj : ∀ ε : ℝ, |ε| = 1 → Injective (h ε) := by
    rintro ε hε ⟨x, t⟩ ⟨x', u⟩ e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
    have hm' : ε * ((t : ℝ) - u) = 2 * m := by
      refine mul_left_cancel₀ Real.pi_ne_zero ?_
      linarith
    rcases (abs_eq zero_le_one).1 hε with rfl | rfl <;>
    · have h1 : (-1 : ℤ) < m := by
        exact_mod_cast (show (-1 : ℝ) < m by
          linarith [t.2.1, t.2.2, u.2.1, u.2.2])
      have h2 : m < (1 : ℤ) := by
        exact_mod_cast (show (m : ℝ) < 1 by
          linarith [t.2.1, t.2.2, u.2.1, u.2.2])
      obtain rfl : m = 0 := by omega
      refine Prod.ext rfl (Subtype.ext ?_)
      push_cast at hm'
      linarith
  let Φ : G.Space → S.carrier × Circle := G.desc (h (-1)) (h 1) h₀
  have hcont : ∀ ε : ℝ, Continuous (h ε) := fun ε => continuous_fst.prodMk
    (Circle.exp.continuous.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
  have hbij : Bijective Φ := by
    refine ⟨fun p q e => ?_, fun ⟨x, z⟩ => ?_⟩
    · rcases G.exists_inl_or_inr p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases G.exists_inl_or_inr q with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact congrArg G.inl (hinj (-1) (by norm_num) e)
      · exact hglue a b e
      · exact (hglue b a e.symm).symm
      · exact congrArg G.inr (hinj 1 (by norm_num) e)
    · obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Ioc (-Real.pi) Real.pi, Circle.exp θ = z :=
        ⟨_, ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, Circle.exp_arg z⟩
      rcases le_total θ 0 with hle | hle
      · refine ⟨G.inl (x, ⟨-θ / Real.pi, div_nonneg (neg_nonneg.2 hle) Real.pi_pos.le,
          (div_le_one Real.pi_pos).2 (by linarith [hθ.1])⟩), ?_⟩
        refine Prod.ext rfl (congrArg Circle.exp ?_)
        field_simp
      · refine ⟨G.inr (x, ⟨θ / Real.pi, div_nonneg hle Real.pi_pos.le,
          (div_le_one Real.pi_pos).2 hθ.2⟩), ?_⟩
        refine Prod.ext rfl (congrArg Circle.exp ?_)
        field_simp
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hbij)
    (G.continuous_desc (h := h₀) (hcont (-1)) (hcont 1))⟩

end Canon.Bordism

end
