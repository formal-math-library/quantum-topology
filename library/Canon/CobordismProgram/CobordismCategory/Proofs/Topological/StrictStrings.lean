import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.CollaredStrings
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.NerveStrings
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.StrictLifts

/-!
# Strings with strict lifts through a Serre fibration

Let `θ` be a Serre fibration.  A family over a simplex of strings of embedded bordisms with lifts to
the space of frames of `θ`, which has strict lifts through `θ` over the boundary, deforms to a
family with strict lifts, relative to the boundary.  So the families with strict lifts are a model
of the families with lifts to the space of frames.

## Main definitions

* `ComparisonTheorems.StringFamilies.imageClass F hinj`: the images of the families of a class.

## Main results

* `ComparisonTheorems.StringFamilies.isWeakEquivalence_pushHom_of_deformation`
* `ComparisonTheorems.StringFamilies.isWeakEquivalence_push_toFrames`
-/

open Set CobordismProgram.Submanifolds CobordismProgram.Topological CobordismProgram.Stages
open CobordismProgram.CutsResolution FurtherTheorems.TangentialFibration CategoryTheory HigherCat
open TopCat hiding carrier
open Canon (TopologicalSimplex)
open scoped unitInterval

noncomputable section

namespace ComparisonTheorems.StringFamilies

/-! ### Classes of families -/

section Image

variable {M N : Type} (F : FamilyClass M) (G : FamilyClass N) {f : M → N}
  (hinj : Function.Injective f)

/-- The images of the families of a class under an injective map. -/
def imageClass : FamilyClass N where
  IsMember y := ∃ x, F.IsMember x ∧ f ∘ x = y
  comp := by
    rintro P Q _ _ _ ⟨x, hx, rfl⟩ φ
    exact ⟨x ∘ φ, F.comp hx φ, rfl⟩
  glue := by
    intro P ι _ _ y C hC hcov hy
    choose x hx hxy using hy
    choose j hj using hcov
    have key : ∀ i (s : C i), x (j s) ⟨s, hj s⟩ = x i s := fun i s ↦
      hinj ((congrFun (hxy (j s)) ⟨s, hj s⟩).trans (congrFun (hxy i) s).symm)
    refine ⟨fun s ↦ x (j s) ⟨s, hj s⟩, F.glue C hC (fun s ↦ ⟨j s, hj s⟩) fun i ↦ ?_,
      funext fun s ↦ congrFun (hxy (j s)) ⟨s, hj s⟩⟩
    simp only [key]
    exact hx i

/-- **A criterion for weak equivalences.** An injective map of classes of families is a weak
equivalence when every family over a simplex whose boundary lies in the image deforms into the
image, keeping the boundary there. -/
theorem isWeakEquivalence_pushHom_of_deformation
    (hf : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → G.IsMember (f ∘ v))
    (hdef : ∀ (l : ℕ) (v : TopologicalSimplex l → N), G.IsMember v →
      (imageClass F hinj).IsMember (fun s : {s : TopologicalSimplex l // ∃ j, s.1 j = 0} ↦ v s.1) →
      ∃ W : TopologicalSimplex l × I → N, G.IsMember W ∧ (∀ s, W (s, 0) = v s) ∧
        (imageClass F hinj).IsMember (fun s ↦ W (s, 1)) ∧
        (imageClass F hinj).IsMember
          (fun z : {s : TopologicalSimplex l // ∃ j, s.1 j = 0} × I ↦ W (z.1.1, z.2))) :
    IsWeakEquivalence (F.pushHom G f hf) := by
  have h : ∀ {P : Type} [TopologicalSpace P] (y : P → N), (imageClass F hinj).IsMember y →
      G.IsMember y := by
    rintro P _ _ ⟨x, hx, rfl⟩
    exact hf x hx
  have h₁ := FamilyClass.isWeakEquivalence_inclHom_of_deformation h hdef
  let φ : F.space ⟶ (imageClass F hinj).space := F.pushHom _ f fun x hx ↦ ⟨x, hx, rfl⟩
  have : ∀ L, IsIso (φ.app L) := fun L ↦ by
    rw [isIso_iff_bijective]
    refine ⟨fun x x' h ↦ Subtype.ext (hinj.comp_left (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have := NatIso.isIso_of_isIso_app φ
  exact (isWeakEquivalence_of_isIso φ).comp ((Bridge.isWeakEquivalence_iff _).1 h₁)

end Image

/-! ### Strict lifts -/

variable {d p : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, infiniteGrassmannian d)}

/-- An injective map of the structures is injective on strings. -/
theorem injective_push {Y Y' : Type} {f : Y → Y'} (hf : Function.Injective f) :
    Function.Injective (StringGraph.push f : StringGraph Y p → StringGraph Y' p) := fun x y h ↦ by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  exact Prod.ext h₁ ((Function.injective_id.prodMap hf).image_injective h₂)

/-- The string of the composition of a lift with a map. -/
theorem push_liftString {N : ℕ} {X₀ P Y Y' : Type} [TopologicalSpace X₀]
    {θ₀ : C(X₀, infiniteGrassmannian d)} {v : P → (Fin (p + 1) → ℝ) × Member (kind θ₀ (N + 1))}
    (g : (familyGraph fun s ↦ (v s).2) → Y) (f : Y → Y') (s : P) :
    StringGraph.push f (liftString g s) = liftString (f ∘ g) s := by
  refine congrArg (Prod.mk (v s).1) ((restrict_mapGraph _ _ _ _).symm.trans
    (congrArg (GMTW.restrict · _ _) (Set.ext fun z ↦ ?_)))
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, ⟨e, he, rfl⟩, rfl⟩

/-- Strings with strict lifts have lifts to the space of frames. -/
theorem isMember_push_toFrames {P : Type} [TopologicalSpace P]
    {x : P → StringGraph X p} (hx : (freeClass θ p).IsMember x) :
    (freeClass (frames θ) p).IsMember (StringGraph.push (toFrames θ) ∘ x) := by
  obtain ⟨N, h⟩ := hx.1
  obtain ⟨v, hv, hvx⟩ := h N le_rfl
  obtain ⟨g, hg, -, rfl⟩ := exists_lift hv hx hvx
  rw [show StringGraph.push (toFrames θ) ∘ liftString g = liftString ((toFrames θ).comp g) from
    funext (push_liftString g (toFrames θ))]
  exact isMember_freeClass hv _ hg

/-- **Strict lifts through a Serre fibration** are a model of the lifts to the space of frames. -/
theorem isWeakEquivalence_push_toFrames (hθ : θ.IsSerreFibration) (p : ℕ) :
    IsWeakEquivalence ((freeClass θ p).pushHom (freeClass (frames θ) p)
      (StringGraph.push (toFrames θ)) fun _ ↦ isMember_push_toFrames) := by
  refine isWeakEquivalence_pushHom_of_deformation _ _
    (injective_push fun x y h ↦ congrArg (·.1.1) h) _ fun l y hy hb ↦ ?_
  obtain ⟨N, h⟩ := hy.1
  obtain ⟨v, hv, hvy⟩ := h N le_rfl
  obtain ⟨g, hg, hs, rfl⟩ := exists_lift hv hy hvy
  obtain ⟨x, hx, hxy⟩ := hb
  obtain ⟨f, H, hf, hH, hH₀, hH₁, hHb⟩ := exists_deformation hv.1.1.2.2.2.1.isSubmanifold
    (isClosed_of_closure_subset fun q hq ↦ hv.1.1.2.2.2.1.isClosed q hq trivial) hθ g fun q hq ↦ by
      have h : (finiteCoordinates (N + 1) (clampPoint hv q).1.1, g q) ∈ (liftString g q.1.2).2 := by
        refine ⟨⟨_, (clampPoint hv q).2, Prod.ext rfl (hs q).symm⟩, ?_⟩
        rw [mem_ofPred_eq, time_finiteCoordinates]
        exact time_clampPoint hv q
      rw [← show StringGraph.push (toFrames θ) (x ⟨q.1.2, hq⟩) = liftString g q.1.2 from
        congrFun hxy ⟨q.1.2, hq⟩] at h
      obtain ⟨z, -, hz⟩ := h
      exact ⟨z.2, congrArg Prod.snd hz⟩
  have hv' := FamilyClass.comp _ hv (ContinuousMap.fst (α := TopologicalSimplex l) (β := I))
  let G : C(familyGraph fun q : TopologicalSimplex l × I ↦ (v q.1).2, FrameSpace θ) :=
    H.comp ⟨fun q ↦ (⟨(q.1.1, q.1.2.1), q.2⟩, q.1.2.2), by fun_prop⟩
  have key : ∀ s u (k : (familyGraph fun s ↦ (v s).2) → FrameSpace θ), (∀ q, q.1.2 = s →
      H (q, u) = k q) → liftString (v := v ∘ Prod.fst) G (s, u) = liftString k s :=
    fun s u k hk ↦ congrArg (Prod.mk (v s).1) (congrArg (GMTW.restrict · _ _) (Set.ext fun z ↦
      exists_congr fun e ↦ exists_congr fun he ↦ by
        rw [← hk ⟨(e, s), he⟩ rfl]
        rfl))
  refine ⟨liftString (v := v ∘ Prod.fst) G, isMember_freeClass hv' G fun q ↦ ?_, fun s ↦
    key s 0 g fun q _ ↦ hH₀ q, ⟨liftString f, isMember_freeClass hv f fun q ↦ (hf q).trans (hg q),
      funext fun s ↦ ?_⟩, ⟨fun z ↦ x z.1, FamilyClass.comp _ hx .fst, funext fun z ↦ ?_⟩⟩
  · exact (hH _ _).trans (hg _)
  · exact (push_liftString f (toFrames θ) s).trans (key s 1 _ fun q _ ↦ hH₁ q).symm
  · exact (congrFun hxy z.1).trans (key z.1.1 z.2 g fun q hq ↦ hHb q (hq ▸ z.1.2) z.2).symm

end ComparisonTheorems.StringFamilies
