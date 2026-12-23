import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.Solutions

/-!
# Schemes of solutions over different rings
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MvPolynomial

noncomputable section

namespace ComplementaryLemmas.solutions

variable (K : Type u) [CommRing K] {σ : Type} (e : Set (MvPolynomial σ ℤ))

/-- The tautological solution. -/
def tautological (i : σ) : Γ((solutions K e).left, ⊤) := coord (𝟙 (solutions K e)) i

variable {K e}

theorem appTop_tautological {T : Over (Spec (.of K))} (f : T ⟶ solutions K e) (i : σ) :
    f.left.appTop (tautological K e i) = coord f i :=
  (coord_comp f (𝟙 _) i).symm.trans (by rw [Category.comp_id])

variable {W : Scheme.{u}}

theorem aeval_appTop_tautological (a : W ⟶ (solutions K e).left) {p : MvPolynomial σ ℤ}
    (hp : p ∈ e) : aeval (fun i => a.appTop (tautological K e i)) p = 0 := by
  have h := aeval_coord (Over.homMk a rfl : Over.mk (a ≫ (solutions K e).hom) ⟶ _) hp
  rwa [← funext (appTop_tautological _)] at h

theorem exists_left (b : W ⟶ Spec (.of K)) (v : σ → Γ(W, ⊤)) (hv : ∀ p ∈ e, aeval v p = 0) :
    ∃ a : W ⟶ (solutions K e).left, a ≫ (solutions K e).hom = b ∧
      ∀ i, a.appTop (tautological K e i) = v i :=
  ⟨(mk (T := Over.mk b) v hv).left, Over.w (mk (T := Over.mk b) v hv), fun i =>
    (appTop_tautological _ i).trans (coord_mk (T := Over.mk b) v hv i)⟩

theorem ext_left {a a' : W ⟶ (solutions K e).left}
    (h : a ≫ (solutions K e).hom = a' ≫ (solutions K e).hom)
    (h' : ∀ i, a.appTop (tautological K e i) = a'.appTop (tautological K e i)) : a = a' := by
  let f : Over.mk (a ≫ (solutions K e).hom) ⟶ solutions K e := Over.homMk a rfl
  let f' : Over.mk (a ≫ (solutions K e).hom) ⟶ solutions K e := Over.homMk a' h.symm
  exact congrArg CommaMorphism.left (hom_ext (f := f) (g := f') fun i =>
    (appTop_tautological f i).symm.trans ((h' i).trans (appTop_tautological f' i)))

/-- The solutions over `L` are the base change of the solutions over `K`. -/
theorem exists_isPullback {L : Type u} [CommRing L] (s : Spec (.of L) ⟶ Spec (.of K)) :
    ∃ β : (solutions L e).left ⟶ (solutions K e).left,
      IsPullback β (solutions L e).hom (solutions K e).hom s ∧
        ∀ i, β.appTop (tautological K e i) = tautological L e i := by
  obtain ⟨β, hβ, hβ'⟩ := exists_left (K := K) (e := e) ((solutions L e).hom ≫ s)
    (tautological L e) fun p hp => aeval_coord (𝟙 (solutions L e)) hp
  refine ⟨β, ⟨⟨hβ⟩, ?_⟩, hβ'⟩
  have key (c : PullbackCone (solutions K e).hom s) := exists_left (K := L) (e := e) c.snd
    (fun i => c.fst.appTop (tautological K e i)) fun p hp => aeval_appTop_tautological _ hp
  choose f hf hf' using key
  have hfβ (W : Scheme.{u}) (g : W ⟶ (solutions L e).left) (i : σ) :
      (g ≫ β).appTop (tautological K e i) = g.appTop (tautological L e i) := by
    rw [Scheme.Hom.comp_appTop, ← hβ']
    rfl
  refine ⟨PullbackCone.IsLimit.mk _ f (fun c => ext_left ?_ fun i => ?_) hf fun c m h₁ h₂ =>
    ext_left (h₂.trans (hf c).symm) fun i => ?_⟩
  · rw [Category.assoc, hβ, ← Category.assoc, hf, c.condition]
  · rw [hfβ, hf']
  · rw [← hfβ, h₁, hf']

end ComplementaryLemmas.solutions
