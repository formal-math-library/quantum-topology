import Canon.Bridge.Proofs.TensorCat.TC.Universe.HigherCategory.TensorMorita.Model
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.Level
import Canon.Bridge.Proofs.TensorCat.TC.Universe.SegalSpace.MorphismIso
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.Classification.FirstLine
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CodeMapEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CompositeTransport
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RelativeProduct.Composite

/-!
# Exhaustive cells that compose reflect equivalences

In a complete injectively fibrant 3-fold Segal space two cells lie in one component exactly when
morphisms between them have inverse classes. Where all morphisms are cells of bimodule categories,
functors and transformations and these compose as such, inverse classes are those of mutually
inverse transformations, of inverse bimodule functors and of inverse bimodule categories.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace Canon

open MultiSimplicialSpace SimplicialSpace

attribute [local instance] BimoduleCategory.regular

/-- In an injectively fibrant multi-simplicial space with complete line along the first index,
objects `x`, `y` lie in one component exactly when there are morphisms in two given families, each
meeting every component, whose composites have identity classes. -/
theorem MultiSimplicialSpace.π₀_mk_eq_iff_exists_families {n : ℕ}
    {W : MultiSimplicialSpace.{w} (n + 1)} {x y : W.Object} (hW : IsInjectivelyFibrant W)
    (hc : (firstLine' W).IsCompleteSegalSpace) {ι κ : Type*} {u : ι → (Hom x y).Object}
    {v : κ → (Hom y x).Object} (hu : Function.Surjective fun a ↦ SSet.π₀.mk (u a))
    (hv : Function.Surjective fun b ↦ SSet.π₀.mk (v b)) :
    SSet.π₀.mk x = SSet.π₀.mk y ↔ ∃ a b,
      HomClass'.comp hc.toIsSegalSpace (morphismClass' (u a)) (morphismClass' (v b)) =
          morphismClass' (identity x) ∧
        HomClass'.comp hc.toIsSegalSpace (morphismClass' (v b)) (morphismClass' (u a)) =
          morphismClass' (identity y) := by
  have := hc.isKan
  rw [π₀_mk_eq_iff_exists_inverse' hW hc]
  constructor
  · rintro ⟨f, g, hfg, hgf⟩
    obtain ⟨a, ha⟩ := hu (SSet.π₀.mk f)
    obtain ⟨b, hb⟩ := hv (SSet.π₀.mk g)
    exact ⟨a, b, by rw [morphismClass_eq_of_π₀_mk_eq' ha, morphismClass_eq_of_π₀_mk_eq' hb, hfg,
        morphismClass_identity'],
      by rw [morphismClass_eq_of_π₀_mk_eq' ha, morphismClass_eq_of_π₀_mk_eq' hb, hgf,
        morphismClass_identity']⟩
  · rintro ⟨a, b, hab, hba⟩
    exact ⟨u a, v b, hab.trans (morphismClass_identity' x), hba.trans (morphismClass_identity' y)⟩

/-- A composite of morphisms has the class of an identity exactly when it lies in its component. -/
theorem MultiSimplicialSpace.IsComposite.comp_eq_identity_iff {n : ℕ}
    {W : MultiSimplicialSpace.{w} (n + 1)} {x y : W.Object} (hW : IsInjectivelyFibrant W)
    (hS : (firstLine' W).IsSegalSpace) {f : (Hom x y).Object} {g : (Hom y x).Object}
    {h : (Hom x x).Object} {σ : W.Simplices 2} (hσ : IsComposite f g h σ) :
    HomClass'.comp hS (morphismClass' f) (morphismClass' g) = morphismClass' (identity x) ↔
      SSet.π₀.mk h = SSet.π₀.mk (identity x) := by
  have := hS.isKan
  rw [← hσ.morphismClass_eq' hS]
  exact ⟨π₀_mk_eq_of_morphismClass_eq' hW, morphismClass_eq_of_π₀_mk_eq'⟩

namespace TensorMoritaCells

variable {k : Type w} [Field k] {X : GammaSpace.{w} 3} {A : TensorMoritaCells k X}

/-- Exhaustive cells that compose as functors and bimodule categories reflect equivalences. -/
theorem reflectsEquivalences (hX : IsInjectivelyFibrant X)
    (hc : (X.level 1).IsCompleteNFoldSegalSpace) (hE : A.IsExhaustive) (hF : A.ComposesFunctors)
    (hB : A.ComposesBimodules) : A.ReflectsEquivalences := by
  obtain ⟨-, hE₁, hE₂, hE₃, -⟩ := hE
  obtain ⟨hF₁, hF₂, functorComp, hF₃⟩ := hF
  obtain ⟨hB₁, bimoduleComp, hB₂, -⟩ := hB
  have fib : IsInjectivelyFibrant (X.level 1) := hX.gammaLevel (SegalGamma.mk 1)
  have dir := hc.isCompleteSegalSpace_direction fib
  have reflects₃ : ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      (F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier),
      SSet.π₀.mk (A.functor F) = SSet.π₀.mk (A.functor G) ↔ Nonempty (F ≅ G) := by
    intro C D M N F G
    have fib₂ : IsInjectivelyFibrant (Hom (A.obj C) (A.obj D)) := isInjectivelyFibrant_hom _ _ fib
    have fib₃ : IsInjectivelyFibrant (Hom (A.bimodule M) (A.bimodule N)) :=
      isInjectivelyFibrant_hom _ _ fib₂
    have line := isCompleteSegalSpace_firstLine fib₃
      (isCompleteSegalSpace_direction_hom_of_forall fib₂
        (isCompleteSegalSpace_direction_hom_of_forall fib dir _ _) _ _)
    rw [π₀_mk_eq_iff_exists_families fib₃ line (hE₃ F G).2 (hE₃ G F).2]
    suffices ∀ (η : F ⟶ G) (θ : G ⟶ F), (_ ∧ _ ↔ η ≫ θ = 𝟙 F ∧ θ ≫ η = 𝟙 G) from
      (exists_congr fun η ↦ exists_congr fun θ ↦ this η θ).trans
        ⟨fun ⟨η, θ, h₁, h₂⟩ ↦ ⟨⟨η, θ, h₁, h₂⟩⟩,
          fun ⟨e⟩ ↦ ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
    intro η θ
    obtain ⟨σ, hσ⟩ := (hF₁ F).2 η θ
    obtain ⟨τ, hτ⟩ := (hF₁ G).2 θ η
    rw [hσ.comp_eq_identity_iff fib₃ line.toIsSegalSpace,
      hτ.comp_eq_identity_iff fib₃ line.toIsSegalSpace, (hF₁ F).1, (hF₁ G).1]
    exact ⟨fun h ↦ ⟨(hE₃ F F).1 h.1, (hE₃ G G).1 h.2⟩,
      fun h ↦ ⟨congrArg (fun t ↦ SSet.π₀.mk (A.transformation t)) h.1,
        congrArg (fun t ↦ SSet.π₀.mk (A.transformation t)) h.2⟩⟩
  have reflects₂ : ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
      (M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier),
      SSet.π₀.mk (A.bimodule M) = SSet.π₀.mk (A.bimodule N) ↔
        AreBimoduleEquivalent k C.carrier D.carrier M.carrier N.carrier := by
    intro C D M N
    have fib₂ : IsInjectivelyFibrant (Hom (A.obj C) (A.obj D)) := isInjectivelyFibrant_hom _ _ fib
    have line := isCompleteSegalSpace_firstLine fib₂
      (isCompleteSegalSpace_direction_hom_of_forall fib dir _ _)
    rw [π₀_mk_eq_iff_exists_families fib₂ line (hE₂ M N) (hE₂ N M)]
    refine exists_congr fun F ↦ exists_congr fun G ↦ ?_
    rw [(hF₃ F G).1.comp_eq_identity_iff fib₂ line.toIsSegalSpace,
      (hF₃ G F).1.comp_eq_identity_iff fib₂ line.toIsSegalSpace, hF₂ M, hF₂ N, reflects₃,
      reflects₃]
  refine ⟨fun C D ↦ ?_, reflects₂, reflects₃⟩
  have line := isCompleteSegalSpace_firstLine fib dir
  rw [π₀_mk_eq_iff_exists_families fib line (hE₁ C D) (hE₁ D C)]
  have key : ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
      (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier)
      (N : FiniteBimoduleCat.{w, w, w + 1} k D.carrier C.carrier),
      HomClass'.comp line.toIsSegalSpace (morphismClass' (A.bimodule M))
          (morphismClass' (A.bimodule N)) = morphismClass' (identity (A.obj C)) ↔
        M.IsComposite N (FiniteTensorCat.regularBimodule k C) := by
    intro C D M N
    constructor
    · intro h
      obtain ⟨P, B, hB⟩ := FiniteBimoduleCat.exists_isComposite M N
      rw [(hB₂ B hB).comp_eq_identity_iff fib line.toIsSegalSpace, hB₁, reflects₂] at h
      obtain ⟨S, hS⟩ := h
      have := BimoduleFunctor.isEquivalence_toFunctor hS
      exact FiniteBimoduleCat.IsComposite.of_equivalence ⟨B, hB⟩ S
    · rintro ⟨B, hB⟩
      rw [(hB₂ B hB).comp_eq_identity_iff fib line.toIsSegalSpace, hB₁]
  exact exists_congr fun M ↦ exists_congr fun N ↦ and_congr (key M N) (key N M)

end TensorMoritaCells

end Canon
