/-
Gluings, diffeomorphisms and disjoint unions of bordisms, part by part.
-/
import Canon.Bordism.Gluing
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.Parts

/-!
# Parts of gluings and of equivalences

When a locally constant function on a glued bordism restricts to given functions on the pieces,
its part of one value is glued of the parts of the pieces.  A diffeomorphism of bordisms that
respects the functions restricts to the parts, and keeps the collars there.

## Main results

* `FieldTheoryResults.RTDefect.isGluing_bordismPart`: parts of a gluing are glued.
* `FieldTheoryResults.RTDefect.fiberDiffeomorph`: the same for closed manifolds.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace BordismB

noncomputable section

namespace FieldTheoryResults.RTDefect

section Maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X Y : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace Y] [ChartedSpace H Y]
  {U : Opens X} {V : Opens Y} {f : X → Y} {g : U → V}

/-- The restriction of a continuous map to open subsets is continuous. -/
theorem continuous_restrict_of_eq (hf : Continuous f) (hg : ∀ x, (g x : Y) = f x) :
    Continuous g :=
  Topology.IsInducing.subtypeVal.continuous_iff.2
    ((hf.comp continuous_subtype_val).congr fun x => (hg x).symm)

/-- The restriction of a local diffeomorphism to open subsets is one, point by point. -/
theorem isLocalDiffeomorphAt_restrict_of_eq (hf : Continuous f) (hg : ∀ x, (g x : Y) = f x)
    {x : U} (h : IsLocalDiffeomorphAt I I ∞ f (x : X)) : IsLocalDiffeomorphAt I I ∞ g x := by
  refine Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
    (Manifold.isLocalDiffeomorph_subtype_val V _) ?_
    (continuous_restrict_of_eq hf hg).continuousAt
  rw [show (Subtype.val : V → Y) ∘ g = f ∘ Subtype.val from funext hg]
  exact (Manifold.isLocalDiffeomorph_subtype_val U x).comp _ _ h

/-- The restriction of a local diffeomorphism to open subsets keeps the orientations it keeps. -/
theorem preservesAt_restrict_of_eq [IsManifold I ∞ X] [IsManifold I ∞ Y]
    {o : Manifold.Orientation I X}
    {o' : Manifold.Orientation I Y} (hf : Continuous f) (hg : ∀ x, (g x : Y) = f x) {x : U}
    (h : IsLocalDiffeomorphAt I I ∞ f (x : X)) (ho : o.PreservesAt o' f (x : X)) :
    (o.restrictOpens U).PreservesAt (o'.restrictOpens V) g x := by
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : V → Y))
    (o'.restrictOpens_preserves V (g x)) ?_
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    ((isLocalDiffeomorphAt_restrict_of_eq hf hg h).mdifferentiableAt (by simp))
  rw [show (Subtype.val : V → Y) ∘ g = f ∘ Subtype.val from funext hg]
  exact Manifold.Orientation.PreservesAt.comp ho (o.restrictOpens_preserves U x)
    (h.mdifferentiableAt (by simp)) ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)

end Maps

variable {K : Type*} {m : ℕ}

section Gluing

variable {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {c₁ : LocallyConstant W₁.carrier K} {c₂ : LocallyConstant W₂.carrier K}
  {c : LocallyConstant X.carrier K} {cM : LocallyConstant M.carrier K}
  {cN : LocallyConstant N.carrier K} {cP : LocallyConstant P.carrier K}
  (hM₁ : ∀ x, c₁ (W₁.inEnd x) = cM x) (hN₁ : ∀ y, c₁ (W₁.outEnd y) = cN y)
  (hN₂ : ∀ y, c₂ (W₂.inEnd y) = cN y) (hP₂ : ∀ z, c₂ (W₂.outEnd z) = cP z)
  (hM : ∀ x, c (X.inEnd x) = cM x) (hP : ∀ z, c (X.outEnd z) = cP z)

/-- The map of the parts of the first piece of a gluing into the part of the whole. -/
def partLeft (hj₁ : ∀ w, c (j₁ w) = c₁ w) (r : K) (w : (bordismPart W₁ c₁ hM₁ hN₁ r).carrier) :
    (bordismPart X c hM hP r).carrier :=
  ⟨j₁ w.1, (hj₁ w.1).trans w.2⟩

/-- The map of the parts of the second piece of a gluing into the part of the whole. -/
def partRight (hj₂ : ∀ w, c (j₂ w) = c₂ w) (r : K) (w : (bordismPart W₂ c₂ hN₂ hP₂ r).carrier) :
    (bordismPart X c hM hP r).carrier :=
  ⟨j₂ w.1, (hj₂ w.1).trans w.2⟩

/-- **Parts of a gluing are glued.**  If the function on the whole restricts to the functions of
the pieces, the part of a value is glued of the parts of that value. -/
theorem isGluing_bordismPart (hg : IsGluing W₁ W₂ X j₁ j₂) (hj₁ : ∀ w, c (j₁ w) = c₁ w)
    (hj₂ : ∀ w, c (j₂ w) = c₂ w) (r : K) :
    IsGluing (bordismPart W₁ c₁ hM₁ hN₁ r) (bordismPart W₂ c₂ hN₂ hP₂ r) (bordismPart X c hM hP r)
      (partLeft hM₁ hN₁ hM hP hj₁ r) (partRight hN₂ hP₂ hM hP hj₂ r) := by
  refine IsGluing.mk (continuous_restrict_of_eq hg.continuous_left fun _ => rfl)
    (continuous_restrict_of_eq hg.continuous_right fun _ => rfl)
    (fun a b h => Subtype.ext (hg.injective_left (congrArg Subtype.val h)))
    (fun a b h => Subtype.ext (hg.injective_right (congrArg Subtype.val h))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_
  · refine eq_univ_of_forall fun x => ?_
    rcases (eq_univ_iff_forall.1 hg.range_union x.1) with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact Or.inl ⟨⟨w, (hj₁ w).symm.trans ((congrArg c hw).trans x.2)⟩, Subtype.ext hw⟩
    · exact Or.inr ⟨⟨w, (hj₂ w).symm.trans ((congrArg c hw).trans x.2)⟩, Subtype.ext hw⟩
  · intro w₁ w₂
    constructor
    · intro h
      obtain ⟨y, h₁, h₂⟩ := (hg.eq_iff w₁.1 w₂.1).1 (congrArg Subtype.val h)
      have hy : cN y = r := ((hN₁ y).symm.trans (congrArg c₁ h₁.symm)).trans w₁.2
      exact ⟨⟨y, hy⟩, Subtype.ext h₁, Subtype.ext h₂⟩
    · rintro ⟨y, rfl, rfl⟩
      exact Subtype.ext ((hg.eq_iff _ _).2 ⟨y.1, rfl, rfl⟩)
  · exact fun w hw => isLocalDiffeomorphAt_restrict_of_eq hg.continuous_left (fun _ => rfl)
      (hg.isLocalDiffeomorphAt_left w.1 (fun ⟨p, hp, hpw⟩ => hw
        ⟨(p.1, ⟨p.2, ((hN₁ p.2).symm.trans (apply_outCollar_eq W₁ c₁ p).symm).trans
          ((congrArg c₁ hpw).trans w.2)⟩), hp, Subtype.ext hpw⟩))
  · intro w hw
    have hw' : w.1 ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := fun ⟨p, hp, hpw⟩ => hw
      ⟨(p.1, ⟨p.2, ((hN₁ p.2).symm.trans (apply_outCollar_eq W₁ c₁ p).symm).trans
        ((congrArg c₁ hpw).trans w.2)⟩), hp, Subtype.ext hpw⟩
    exact preservesAt_restrict_of_eq hg.continuous_left (fun _ => rfl)
      (hg.isLocalDiffeomorphAt_left w.1 hw') (hg.preservesAt_left w.1 hw')
  · exact fun w hw => isLocalDiffeomorphAt_restrict_of_eq hg.continuous_right (fun _ => rfl)
      (hg.isLocalDiffeomorphAt_right w.1 (fun ⟨p, hp, hpw⟩ => hw
        ⟨(p.1, ⟨p.2, ((hN₂ p.2).symm.trans (apply_inCollar_eq W₂ c₂ p).symm).trans
          ((congrArg c₂ hpw).trans w.2)⟩), hp, Subtype.ext hpw⟩))
  · intro w hw
    have hw' : w.1 ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := fun ⟨p, hp, hpw⟩ => hw
      ⟨(p.1, ⟨p.2, ((hN₂ p.2).symm.trans (apply_inCollar_eq W₂ c₂ p).symm).trans
        ((congrArg c₂ hpw).trans w.2)⟩), hp, Subtype.ext hpw⟩
    exact preservesAt_restrict_of_eq hg.continuous_right (fun _ => rfl)
      (hg.isLocalDiffeomorphAt_right w.1 hw') (hg.preservesAt_right w.1 hw')
  · intro y
    have heq : (Subtype.val : (bordismPart X c hM hP r).carrier → X.carrier) ∘
        bicollar (bordismPart W₁ c₁ hM₁ hN₁ r) (bordismPart W₂ c₂ hN₂ hP₂ r)
          (partLeft hM₁ hN₁ hM hP hj₁ r) (partRight hN₂ hP₂ hM hP hj₂ r) =
        bicollar W₁ W₂ j₁ j₂ ∘ Prod.map id Subtype.val := by
      funext p
      obtain ⟨s, z⟩ := p
      show Subtype.val _ = bicollar W₁ W₂ j₁ j₂ (s, z.1)
      simp only [bicollar]
      split_ifs <;> rfl
    have hloc := ((((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0).prodMap
      (Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 m) (n := ∞) (fiberOpens cN r) y))).comp _ _
      (hg.isLocalDiffeomorphAt_bicollar y.1)
    refine Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val (fiberOpens c r) _) (heq ▸ hloc) ?_
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.2
      (heq ▸ hloc.contMDiffAt.continuousAt)
  · obtain ⟨ε, hε, he⟩ := hg.exists_inCollar
    exact ⟨ε, hε, fun p hp => Subtype.ext (he (p.1, p.2.1) hp)⟩
  · obtain ⟨ε, hε, he⟩ := hg.exists_outCollar
    exact ⟨ε, hε, fun p hp => Subtype.ext (he (p.1, p.2.1) hp)⟩

end Gluing

section Diffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X Y : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace Y] [ChartedSpace H Y]

/-- A diffeomorphism that carries the function `c'` back to `c`, restricted to the fibres. -/
def fiberDiffeomorph (ψ : X ≃ₘ^∞⟮I, I⟯ Y) {c : LocallyConstant X K} {c' : LocallyConstant Y K}
    (h : ∀ x, c' (ψ x) = c x) (r : K) :
    fiberOpens c r ≃ₘ^∞⟮I, I⟯ fiberOpens c' r where
  toFun x := ⟨ψ x.1, (h x.1).trans x.2⟩
  invFun y := ⟨ψ.symm y.1, (h (ψ.symm y.1)).symm.trans
    ((congrArg c' (ψ.apply_symm_apply y.1)).trans y.2)⟩
  left_inv x := Subtype.ext (ψ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (ψ.apply_symm_apply y.1)
  contMDiff_toFun := Manifold.contMDiff_opens_iff.2 (ψ.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun :=
    Manifold.contMDiff_opens_iff.2 (ψ.symm.contMDiff.comp contMDiff_subtype_val)

/-- The restricted diffeomorphism keeps the orientations that the diffeomorphism keeps. -/
theorem preserves_fiberDiffeomorph [IsManifold I ∞ X] [IsManifold I ∞ Y]
    {o : Manifold.Orientation I X} {o' : Manifold.Orientation I Y} (ψ : X ≃ₘ^∞⟮I, I⟯ Y)
    (hψ : o.Preserves o' ψ) {c : LocallyConstant X K} {c' : LocallyConstant Y K}
    (h : ∀ x, c' (ψ x) = c x) (r : K) :
    (o.restrictOpens (fiberOpens c r)).Preserves (o'.restrictOpens (fiberOpens c' r))
      (fiberDiffeomorph ψ h r) :=
  Manifold.Orientation.preserves_restrictOpens_of_eq (ψ.contMDiff.of_le (by simp))
    (fun x => hψ x.1) fun _ => rfl

end Diffeomorph

section Equiv

variable {M N : ClosedOrientedManifold m} {W W' : BordismB M N}
  {c : LocallyConstant W.carrier K} {c' : LocallyConstant W'.carrier K}
  {cM : LocallyConstant M.carrier K} {cN : LocallyConstant N.carrier K}
  (hM : ∀ x, c (W.inEnd x) = cM x) (hN : ∀ y, c (W.outEnd y) = cN y)
  (hM' : ∀ x, c' (W'.inEnd x) = cM x) (hN' : ∀ y, c' (W'.outEnd y) = cN y)
  (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier) (h : ∀ w, c' (ψ w) = c w)

end Equiv

end FieldTheoryResults.RTDefect

end
