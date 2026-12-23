import Canon.Lemmas.ClassicalLanglands.BunUnipotent.AffineTorsor
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Translation

/-!
# Lifting a section of the induced torsor

Let `E → Y` be a torsor under a group `Q`, let `F → Z` be a torsor under a group `T` mapped to
`Q`, and let `h : E → F` be equivariant for `T` and invariant under a subgroup `N` of `Q` such
that every point of `Q` is a product of one of `T` and one of `N`. If the descent one-cocycles
of `N` along faithfully flat algebras are coboundaries, then over an affine scheme every section
of `F` lifts to a section of `E`, and any two lifts differ by a unique point of `N`.

## Main results

* `AlgebraicGeometry.exists_lift_section`: the lift.
* `AlgebraicGeometry.existsUnique_lift_translation`: two lifts differ by a unique point of `N`.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct

noncomputable section

namespace AlgebraicGeometry

variable {k : CommRingCat.{u}} {Q N T E F Y Z : Over (Spec k)} [GrpObj Q] [GrpObj N] [GrpObj T]
  [RightActObj Q E] [RightActObj T F] {π : E ⟶ Y} {ρ : F ⟶ Z} {q : Y ⟶ Z} {h : E ⟶ F}
  {i : T ⟶ Q} {j : N ⟶ Q}

/-- A morphism out of the spectrum of an algebra is determined by its restriction to a faithfully
flat algebra. -/
theorem eq_of_overSpecMap_comp_eq {A B : Type u} [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Module.FaithfullyFlat A B]
    {X : Over (Spec k)} {a a' : overSpec (k := k) A ⟶ X}
    (e : overSpecMap (IsScalarTower.toAlgHom k A B) ≫ a =
      overSpecMap (IsScalarTower.toAlgHom k A B) ≫ a') : a = a' := by
  refine (existsUnique_algSpec_map_comp_eq X (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B))
    (RingHom.faithfullyFlat_algebraMap_iff.mpr ‹_›) (isPushout_tensorSquare k A B)
    (overSpecMap (IsScalarTower.toAlgHom k A B) ≫ a) ?_).unique rfl e.symm
  rw [← Category.assoc, ← Category.assoc, overSpecMap_comp, overSpecMap_comp]
  congr 2
  exact AlgHom.ext fun r =>
    ((Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).commutes r).trans
      ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).commutes r).symm

variable [IsMonHom i] [IsMonHom j]

omit [GrpObj N] [IsMonHom j] in
/-- Two points of `E` over one point of `Y` with one image in `F` differ by a unique point
of `N`. -/
theorem existsUnique_lift_translation
    (hE : IsPullback (RightActObj.act (M := Q) (X := E)) (fst E Q) π π)
    (hF : IsPullback (RightActObj.act (M := T) (X := F)) (fst F T) ρ ρ)
    (hT : ∀ {S : Over (Spec k)} (x : S ⟶ E) (τ : S ⟶ T),
      lift x (τ ≫ i) ≫ RightActObj.act ≫ h = lift (x ≫ h) τ ≫ RightActObj.act)
    (hN : ∀ {S : Over (Spec k)} (x : S ⟶ E) (n : S ⟶ N),
      lift x (n ≫ j) ≫ RightActObj.act ≫ h = x ≫ h)
    {S : Over (Spec k)} (hdec : ∀ b : S ⟶ Q, ∃ (τ : S ⟶ T) (n : S ⟶ N), b = (τ ≫ i) * (n ≫ j))
    (hj : ∀ n n' : S ⟶ N, n ≫ j = n' ≫ j → n = n') {x x' : S ⟶ E} (hπ : x ≫ π = x' ≫ π)
    (hh : x ≫ h = x' ≫ h) :
    ∃! n : S ⟶ N, lift x (n ≫ j) ≫ RightActObj.act = x' := by
  obtain ⟨b, hb, hb'⟩ := RightActObj.existsUnique_translation hE x x' hπ
  obtain ⟨τ, n, rfl⟩ := hdec b
  obtain rfl : τ = 1 := by
    refine (RightActObj.existsUnique_translation hF (x ≫ h) (x ≫ h) rfl).unique ?_
      (RightActObj.act_one _)
    conv_rhs => rw [hh, ← hb]
    rw [RightActObj.act_mul]
    simp only [Category.assoc, hN, hT]
  rw [MonObj.one_comp, one_mul] at hb hb'
  exact ⟨n, hb, fun n' hn' => hj n' n (hb' _ hn')⟩

/-- **A section of the induced torsor over an affine scheme lifts.** -/
theorem exists_lift_section [Flat π.left] [Surjective π.left] [LocallyOfFinitePresentation π.left]
    (hE : IsPullback (RightActObj.act (M := Q) (X := E)) (fst E Q) π π)
    (hF : IsPullback (RightActObj.act (M := T) (X := F)) (fst F T) ρ ρ)
    (hq : h ≫ ρ = π ≫ q)
    (hT : ∀ {S : Over (Spec k)} (x : S ⟶ E) (τ : S ⟶ T),
      lift x (τ ≫ i) ≫ RightActObj.act ≫ h = lift (x ≫ h) τ ≫ RightActObj.act)
    (hN : ∀ {S : Over (Spec k)} (x : S ⟶ E) (n : S ⟶ N),
      lift x (n ≫ j) ≫ RightActObj.act ≫ h = x ≫ h)
    (hdec : ∀ (A : Type u) [CommRing A] [Algebra k A] (b : overSpec (k := k) A ⟶ Q),
      ∃ (τ : overSpec (k := k) A ⟶ T) (n : overSpec (k := k) A ⟶ N), b = (τ ≫ i) * (n ≫ j))
    (hj : ∀ (A : Type u) [CommRing A] [Algebra k A] (n n' : overSpec (k := k) A ⟶ N),
      n ≫ j = n' ≫ j → n = n')
    {A : Type u} [CommRing A] [Algebra k A]
    (hG : ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
      [Module.FaithfullyFlat A B] (g : overSpec (k := k) (B ⊗[A] B) ⟶ N),
      overSpecMap ((Algebra.TensorProduct.coface₁₃ A B).restrictScalars k) ≫ g =
        (overSpecMap ((Algebra.TensorProduct.coface₁₂ A B).restrictScalars k) ≫ g) *
          (overSpecMap ((Algebra.TensorProduct.coface₂₃ A B).restrictScalars k) ≫ g) →
      ∃ m : overSpec (k := k) B ⟶ N, g =
        (overSpecMap ((Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k) ≫
          m)⁻¹ *
          (overSpecMap ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k) ≫
            m))
    (u : overSpec (k := k) A ⟶ Y) (t : overSpec (k := k) A ⟶ F) (ht : t ≫ ρ = u ≫ q) :
    ∃ e : overSpec (k := k) A ⟶ E, e ≫ π = u ∧ e ≫ h = t := by
  -- a point over a faithfully flat algebra, moved to lie over `t`
  let P : Over (Spec (CommRingCat.of A)) := Over.mk (pullback.snd π.left u.left)
  have : Flat P.hom := inferInstanceAs (Flat (pullback.snd π.left u.left))
  have : Surjective P.hom := inferInstanceAs (Surjective (pullback.snd π.left u.left))
  have : LocallyOfFinitePresentation P.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd π.left u.left))
  obtain ⟨B, hB, ⟨p⟩⟩ := exists_point_faithfullyFlat P
  let _ : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : overSpec (k := k) B ⟶ overSpec A := overSpecMap (IsScalarTower.toAlgHom k A B)
  have hp : (p.left ≫ pullback.fst π.left u.left) ≫ π.left =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ u.left := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ u.left) (Over.w p)
  let x₀ : overSpec (k := k) B ⟶ E := Over.homMk (p.left ≫ pullback.fst π.left u.left) (by
    rw [← Over.w π]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hp)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w u)).trans (Over.w φ))))
  have hx₀ : x₀ ≫ π = φ ≫ u := Over.OverMorphism.ext hp
  obtain ⟨τ, hτ, -⟩ := RightActObj.existsUnique_translation hF (x₀ ≫ h) (φ ≫ t) (by
    rw [Category.assoc, Category.assoc, hq, ← Category.assoc, hx₀, Category.assoc, ht])
  let x : overSpec (k := k) B ⟶ E := lift x₀ (τ ≫ i) ≫ RightActObj.act
  have hxπ : x ≫ π = φ ≫ u := by
    simp only [x, Category.assoc, hE.w, lift_fst_assoc, hx₀]
  have hxh : x ≫ h = φ ≫ t := by simp only [x, Category.assoc, hT, hτ]
  let p₁ := overSpecMap (k := k)
    ((Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k)
  let p₂ := overSpecMap (k := k)
    ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k)
  have hφ : p₁ ≫ φ = p₂ ≫ φ := by
    simp only [p₁, p₂, φ, overSpecMap_comp]
    congr 1
    exact AlgHom.ext fun r =>
      ((Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).commutes r).trans
        ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).commutes r).symm
  obtain ⟨g, hg, -⟩ := existsUnique_lift_translation hE hF hT hN (hdec _) (hj _)
    (x := p₁ ≫ x) (x' := p₂ ≫ x)
    (by rw [Category.assoc p₁, Category.assoc p₂, hxπ, reassoc_of% hφ])
    (by rw [Category.assoc p₁, Category.assoc p₂, hxh, reassoc_of% hφ])
  let : RightActObj N E := RightActObj.comap j
  have hact : ∀ {S : Over (Spec k)} (y : S ⟶ E) (n : S ⟶ N),
      lift y n ≫ RightActObj.act (M := N) (X := E) = lift y (n ≫ j) ≫ RightActObj.act := by
    intro S y n
    change lift y n ≫ lift (fst E N) (snd E N ≫ j) ≫ _ = _
    rw [comp_lift_assoc, lift_fst, lift_snd_assoc]
  obtain ⟨y, m, hy⟩ := exists_point_descent (G := N) x (g := g) ((hact _ _).trans hg)
    (fun r a a' haa => hj _ a a'
      ((RightActObj.existsUnique_translation hE (r ≫ x) _ (by
        rw [Category.assoc (lift _ _), hE.w, lift_fst_assoc])).unique
        rfl ((hact _ _).symm.trans (haa.symm.trans (hact _ _))))) (hG B)
  rw [hact] at hy
  refine ⟨y, eq_of_overSpecMap_comp_eq (B := B) ?_, eq_of_overSpecMap_comp_eq (B := B) ?_⟩
  · rw [← Category.assoc, hy, Category.assoc, hE.w, lift_fst_assoc, hxπ]
  · rw [← Category.assoc, hy, Category.assoc, hN, hxh]

end AlgebraicGeometry
