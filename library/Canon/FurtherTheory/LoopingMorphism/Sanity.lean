import Canon.Bordism.Higher.BordGamma.Sanity
import Canon.FurtherTheory.ForgetIntervals.Sanity
import Canon.FurtherTheory.LoopingMorphism
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.HigherCat.TrivialTheory.Sanity
import Canon.Lemmas.FurtherTheory.BordismLooping.LoopingMorphism

/-!
# Tests for the morphism from bordisms to looped bordisms

The morphism gives a looped bordism back when its intervals in the new directions have been
forgotten. So it sends a bordism to its copy at height `0`, and every equivalence that holds
bordisms at height `0` gives the same morphism. Where restriction along the completion is an
equivalence, as for bordisms cut along no direction, there is one morphism, up to homotopy. A
symmetric monoidal functor that is constant at the unit is not the morphism. Without new directions
it is the identity on bordisms.
-/

namespace FurtherTheory

namespace LoopingMorphismSanity

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord

section Morphism

variable {d k : ℕ} {A : BordGamma (d + k) d} {B : BordGamma (d + k) (d + k)}
  {b : (B.obj.obj (0 : ℕ)).Obj} {hb : emptyObj B = b}

/-- Theorem 7.4 and Corollary 7.7: there are inverses `s` of the equivalence that forgets intervals,
which hold bordisms at height `0`. The morphism is the extension along the completion of each of
them, followed by the looping of the completion. -/
theorem isLoopingMorphism_iff_isExtensionAlong (d k : ℕ) :
    (∃ s, IsHeightEquivalence (n := d + k) (d := d) (k := k) s) ∧
      ∀ (A : BordGamma (d + k) d) (B : BordGamma (d + k) (d + k)) s Φ, IsHeightEquivalence s →
        (IsLoopingMorphism A B rfl Φ ↔
          IsExtensionAlong A.incl (s ≫ loopGammaMap k B.incl rfl) Φ) :=
  ⟨⟨_, isHeightEquivalence_heightMap (d + k) d k⟩, fun _ _ _ _ hs => isLoopingMorphism_iff hs⟩

/-- Without new directions it compares two completions of one `Γ`-object of bordisms: it is the
identity on bordisms. -/
theorem isLoopingMorphism_zero_iff {A B : BordGamma d d} {Φ : SymmMonoidalFunctor A.obj B.obj} :
    IsLoopingMorphism (k := 0) A B rfl Φ ↔ IsExtensionAlong A.incl B.incl Φ :=
  Iff.of_eq (congrArg (fun f : PBordGamma d d ⟶ A.obj => IsExtensionAlong f B.incl Φ)
    ((congrArg (· ≫ A.incl) (ForgetIntervalsSanity.forgetIntervals_zero d d)).trans
      (Category.id_comp A.incl)))

/-- So the identity functor is the morphism from a bordism category to itself. -/
theorem isLoopingMorphism_id (A : BordGamma d d) :
    IsLoopingMorphism (k := 0) A A rfl (symmMonoidalFun.ofNatTrans (𝟙 A.obj)) :=
  isLoopingMorphism_zero_iff.2 (congrArg SSet.π₀.mk ((objMap_precomp_ofNatTrans A.incl _).trans
    (congrArg symmMonoidalFun.ofNatTrans (Category.comp_id _))))

/-- A looped bordism `x` of any shape, without its intervals in the new directions, is sent to the
image of `x` in `B`, up to a path. -/
theorem π₀_mk_evalAt {Φ : SymmMonoidalFunctor A.obj (loopGamma k B.obj b)}
    (h : IsLoopingMorphism A B hb Φ) (K : (Fin d → SimplexCategory)ᵒᵖ)
    (x : (((loopGamma k (PBordGamma (d + k) (d + k)) (PBordGamma.empty (d + k) (d + k) 0)).obj
      (1 : ℕ)).obj K) _⦋0⦌) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt (loopGamma k B.obj b) K
        (((A.incl.app (1 : ℕ)).app K).app (op ⦋0⦌)
          ((((forgetIntervals (d + k) d k).app (1 : ℕ)).app K).app (op ⦋0⦌) x))).app (op ⦋0⦌) Φ) =
      SSet.π₀.mk ((((loopGammaMap k B.incl hb).app (1 : ℕ)).app K).app (op ⦋0⦌) x) := by
  have h₁ := congrArg (SSet.mapπ₀ (symmMonoidalFun.evalAt (loopGamma k B.obj b) K x)) h
  exact (congrArg (fun f => SSet.π₀.mk (f.app (op ⦋0⦌) Φ))
      (MonoidalFunSanity.precomp_evalAt (forgetIntervals (d + k) d k ≫ A.incl) K x).symm).trans
    (((SSet.mapπ₀_mk _ _).symm.trans (h₁.trans (SSet.mapπ₀_mk _ _))).trans
      (congrArg SSet.π₀.mk (MonoidalFunSanity.evalAt_ofNatTrans _ K x)))

/-- Corollary 7.7: by the universal property of the completion, that restriction along it is an
equivalence of spaces of symmetric monoidal functors, there is a morphism, and it is unique up to
homotopy. -/
theorem exists_isLoopingMorphism_iff
    (hA : IsWeakEquivalence ((symmMonoidalFun.precomp A.incl (loopGamma k B.obj b)).app
      (op (zeroIndex d)))) :
    ∃ Ψ, ∀ Φ, IsLoopingMorphism A B hb Φ ↔
      SSet.π₀.mk (X := (symmMonoidalFun A.obj (loopGamma k B.obj b)).core) Φ = SSet.π₀.mk Ψ := by
  have hu := isWeakEquivalence_precomp_app (forgetIntervals (d + k) d k)
    (isWeakEquivalence_forgetIntervals (d + k) d k ·) (kanComplex_loopGamma_obj B b)
    (op (zeroIndex d))
  have h := (hA.comp hu).bijective_mapπ₀
  obtain ⟨q, hq⟩ := h.2 (SSet.π₀.mk (symmMonoidalFun.ofNatTrans (loopGammaMap k B.incl hb)))
  obtain ⟨Ψ, rfl⟩ := SSet.π₀.mk_surjective q
  exact ⟨Ψ, fun Φ => ⟨fun e => h.1 (Eq.trans e hq.symm), fun e => (congrArg _ e).trans hq⟩⟩

end Morphism

/-- Cut along no direction the universal property holds: there is one morphism from the space of
closed `k`-manifolds to the `k`-fold looping of the bordism `(∞, k)`-category, up to homotopy. -/
theorem exists_isLoopingMorphism_iff_zero {k : ℕ} (A : BordGamma (0 + k) 0)
    (B : BordGamma (0 + k) (0 + k)) :
    ∃ Ψ, ∀ Φ, IsLoopingMorphism (d := 0) A B rfl Φ ↔
      SSet.π₀.mk (X := (symmMonoidalFun A.obj (loopGamma k B.obj _)).core) Φ = SSet.π₀.mk Ψ :=
  exists_isLoopingMorphism_iff (d := 0) (isWeakEquivalence_precomp_app A.incl (fun m K => by
    obtain rfl : K = op (zeroIndex 0) := unop_injective (funext fun i => i.elim0)
    exact (BordGammaSanity.isWeakEquivalence_incl_zero A m).2)
    (kanComplex_loopGamma_obj (d := 0) B _) _)

/-- Without directions, the values of a trivial functor at any two points are joined by a path. -/
theorem π₀_mk_evalAt_eq_of_isTrivialTheory.{u} {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0}
    {Z : (symmMonoidalFun A C).Obj} (hZ : symmMonoidalFun.IsTrivialTheory Z)
    (K : (Fin 0 → SimplexCategory)ᵒᵖ) (p q : ((A.obj (1 : ℕ)).obj K) _⦋0⦌) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt C K p).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt C K q).app (op ⦋0⦌) Z) := by
  obtain ⟨F, hF⟩ := hZ
  have h : SSet.π₀.mk (X := (symmMonoidalFun A C).core) Z =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans (toPointGamma A ≫ F)) := hF
  have key : ∀ r : ((A.obj (1 : ℕ)).obj K) _⦋0⦌,
      SSet.π₀.mk ((symmMonoidalFun.evalAt C K r).app (op ⦋0⦌) Z) =
        SSet.π₀.mk ((symmMonoidalFun.evalAt C K r).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (toPointGamma A ≫ F))) := fun r =>
    (SSet.mapπ₀_mk (symmMonoidalFun.evalAt C K r) Z).symm.trans
      ((congrArg (SSet.mapπ₀ (symmMonoidalFun.evalAt C K r)) h).trans
        (SSet.mapπ₀_mk (symmMonoidalFun.evalAt C K r) _))
  have e : ∀ r : ((A.obj (1 : ℕ)).obj K) _⦋0⦌,
      (symmMonoidalFun.evalAt C K r).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (toPointGamma A ≫ F)) =
        (((toPointGamma A ≫ F).app (1 : ℕ)).app K).app (op ⦋0⦌) r := fun r =>
    (MonoidalFunSanity.evalAt_ofNatTrans ..)
  have h₁ : (((toPointGamma A).app (1 : ℕ)).app K).app (op ⦋0⦌) p =
      (((toPointGamma A).app (1 : ℕ)).app K).app (op ⦋0⦌) q := rfl
  have h₀ : (((toPointGamma A ≫ F).app (1 : ℕ)).app K).app (op ⦋0⦌) p =
      (((toPointGamma A ≫ F).app (1 : ℕ)).app K).app (op ⦋0⦌) q :=
    congrArg (fun t => ((F.app (1 : ℕ)).app K).app (op ⦋0⦌) t) h₁
  exact (key p).trans ((congrArg SSet.π₀.mk ((e p).trans (h₀.trans (e q).symm))).trans
    (key q).symm)

/-- A trivial symmetric monoidal functor is not the morphism: it would send a point to the empty
bordism. -/
theorem not_isLoopingMorphism_of_isTrivialTheory (B : BordGamma 0 0)
    {Φ : SymmMonoidalFunctor B.obj B.obj} (hΦ : symmMonoidalFun.IsTrivialTheory Φ) :
    ¬ IsLoopingMorphism (d := 0) (k := 0) B B rfl Φ := by
  intro h
  obtain ⟨x, y, -, -, hxy⟩ := BordGammaSanity.exists_not_isEquivalentObj_zero B
  refine hxy ((π₀_mk_evalAt (d := 0) (k := 0) h (op (zeroIndex 0)) x).symm.trans
    (Eq.trans ?_ (π₀_mk_evalAt (d := 0) (k := 0) h (op (zeroIndex 0)) y)))
  exact π₀_mk_evalAt_eq_of_isTrivialTheory hΦ _ _ _

end LoopingMorphismSanity

end FurtherTheory
