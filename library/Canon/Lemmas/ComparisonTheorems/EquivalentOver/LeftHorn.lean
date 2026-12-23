import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# Left horns of transformations over a base

Let `q : D ⟶ S` be an inner fibration of simplicial sets, with no condition on `S`, and let `a`
and `b` be transformations of maps from `C` to `D` over the base, with the same source.  If the
components of `a` are invertible in the fibres of `q`, then `a` and `b` are two sides of a prism
over the base.

An edge that is invertible in a fibre need not be coCartesian for `q`: a triangle of `S` with a
degenerate first edge need not be degenerate.  So the prism is built over one simplex of `C` at a
time, where the pullback of `q` is an inner fibration of quasicategories and the first edge of the
triangles considered is vertical.

## Main results

* `ComparisonTheorems.EquivalentOver.exists_prism_extension`: prisms over a quasicategory, prescribed on
  a simplicial subset.
* `ComparisonTheorems.EquivalentOver.exists_prism_of_invertible`: prisms over any base.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits InfinityCat

noncomputable section

namespace ComparisonTheorems.EquivalentOver

variable {A K E B C D S : SSet.{u}}

/-- For a monomorphism `i : A ⟶ K` and an inner fibration `p : E ⟶ B`, the maps from `K` to `E`
are an inner fibration over the compatible pairs of a map from `A` to `E` and one from `K` to
`B`. -/
theorem exists_innerFibration_pairs (i : A ⟶ K) [Mono i] (p : E ⟶ B) [InnerFibration p] :
    ∃ (P : SSet.{u}) (π : (ihom K).obj E ⟶ P) (r : P ⟶ (ihom A).obj E) (s : P ⟶ (ihom K).obj B),
      IsPullback r s ((ihom A).map p) ((MonoidalClosed.pre i).app B) ∧
        π ≫ r = (MonoidalClosed.pre i).app E ∧ π ≫ s = (ihom K).map p ∧ InnerFibration π :=
  let sq := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  ⟨sq.pt, sq.π, sq.fst, sq.snd, sq.isPullback, sq.π_fst, sq.π_snd,
    innerFibration_pullbackObjObjπ sq⟩

/-- Let `p : E ⟶ B` be an inner fibration over a quasicategory, and `a` and `b` transformations of
maps from `K` to `E` with the same source, the components of `a` being invertible.  A prism with
sides `a` and `b` that is given on `A ⊆ K` extends to `K` over any given prism of the base. -/
theorem exists_prism_extension (i : A ⟶ K) [Mono i] (p : E ⟶ B) [InnerFibration p]
    [Quasicategory B] (a b : K ⊗ Δ[1] ⟶ E) (hab : ι₀ ≫ a = ι₀ ≫ b)
    (ha : ∀ k : K _⦋0⦌, E.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a)))
    (w : A ⊗ Δ[2] ⟶ E) (hw₂ : A ◁ stdSimplex.δ 2 ≫ w = i ▷ Δ[1] ≫ a)
    (hw₁ : A ◁ stdSimplex.δ 1 ≫ w = i ▷ Δ[1] ≫ b)
    (z : K ⊗ Δ[2] ⟶ B) (hz₂ : K ◁ stdSimplex.δ 2 ≫ z = a ≫ p)
    (hz₁ : K ◁ stdSimplex.δ 1 ≫ z = b ≫ p) (hzw : w ≫ p = i ▷ Δ[2] ≫ z) :
    ∃ σ : K ⊗ Δ[2] ⟶ E, K ◁ stdSimplex.δ 2 ≫ σ = a ∧ K ◁ stdSimplex.δ 1 ≫ σ = b ∧
      i ▷ Δ[2] ≫ σ = w ∧ σ ≫ p = z := by
  have hE : Quasicategory E := quasicategory_of_innerFibration p
  obtain ⟨P, π, r, s, hP, hr, hs, hπ⟩ := exists_innerFibration_pairs i p
  have : InnerFibration s :=
    ⟨innerFibrations.of_isPullback hP (mem_innerFibrations ((ihom A).map p))⟩
  have : Quasicategory P := quasicategory_of_innerFibration s
  have hπr : ∀ {Z : SSet.{u}} (f : K ⊗ Z ⟶ E), curry f ≫ π ≫ r = curry (i ▷ Z ≫ f) := fun f => by
    rw [hr, curry_pre_app]
  have hπs : ∀ {Z : SSet.{u}} (f : K ⊗ Z ⟶ E), curry f ≫ π ≫ s = curry (f ≫ p) := fun f => by
    rw [hs, curry_natural_right]
  let t : Δ[2] ⟶ P := hP.lift (curry w) (curry z) (by
    rw [← curry_natural_right, hzw, curry_pre_app])
  have ht : ∀ (j : Fin 3) (f : K ⊗ Δ[1] ⟶ E), A ◁ stdSimplex.δ j ≫ w = i ▷ Δ[1] ≫ f →
      K ◁ stdSimplex.δ j ≫ z = f ≫ p →
      P.δ j (SSet.yonedaEquiv t) = π.app _ (SSet.yonedaEquiv (curry f)) := by
    intro j f hf hf'
    rw [← SSet.yonedaEquiv_comp, ← stdSimplex.yonedaEquiv_δ_comp]
    refine congrArg SSet.yonedaEquiv (hP.hom_ext ?_ ?_)
    · rw [Category.assoc, Category.assoc, hπr, ← hf, hP.lift_fst, curry_natural_left]
    · rw [Category.assoc, Category.assoc, hπs, ← hf', hP.lift_snd, curry_natural_left]
  have he : IsCoCartesianEdge π (SSet.yonedaEquiv (curry a)) :=
    isCoCartesianEdge_of_isInvertibleEdge hπ (Edge.mk' _)
      (isInvertibleEdge_curry_of_components a ha)
  obtain ⟨x, h₂, h₁, hx⟩ := he.exists_two_simplex (SSet.yonedaEquiv (curry b)) (by
    rw [δ_yonedaEquiv_curry, δ_yonedaEquiv_curry, whiskerLeft_δ_eq_fst_ι 1 0 (by decide),
      Category.assoc, Category.assoc]
    exact congrArg (fun φ => SSet.yonedaEquiv (MonoidalClosed.curry (fst K Δ[0] ≫ φ))) hab.symm)
    (SSet.yonedaEquiv t) (ht 2 a hw₂ hz₂) (ht 1 b hw₁ hz₁)
  obtain ⟨σ, rfl⟩ : ∃ σ, SSet.yonedaEquiv (curry σ) = x :=
    ⟨uncurry (SSet.yonedaEquiv.symm x), by rw [curry_uncurry, Equiv.apply_symm_apply]⟩
  rw [δ_yonedaEquiv_curry] at h₂ h₁
  rw [← SSet.yonedaEquiv_comp] at hx
  have hx' := SSet.yonedaEquiv.injective hx
  refine ⟨σ, curry_injective (SSet.yonedaEquiv.injective h₂),
    curry_injective (SSet.yonedaEquiv.injective h₁), curry_injective ?_, curry_injective ?_⟩
  · rw [← hπr, reassoc_of% hx', hP.lift_fst]
  · rw [← hπs, reassoc_of% hx', hP.lift_snd]

/-- A map lifts through another one as soon as lifts extend from the boundary of a simplex of its
source to the simplex. -/
theorem exists_lift_of_boundary {X N : SSet.{u}} (φ : X ⟶ N) (ψ : C ⟶ N)
    (h : ∀ (n : ℕ) (c : Δ[n] ⟶ C) (x : (∂Δ[n] : SSet.{u}) ⟶ X), x ≫ φ = ∂Δ[n].ι ≫ c ≫ ψ →
      ∃ y : Δ[n] ⟶ X, ∂Δ[n].ι ≫ y = x ∧ y ≫ φ = c ≫ ψ) :
    ∃ l : C ⟶ X, l ≫ φ = ψ := by
  have hp : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.snd φ ψ) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {x c} sq => ?_⟩
    obtain ⟨y, hy, hyφ⟩ := h n c (x ≫ pullback.fst φ ψ) (by
      rw [Category.assoc, pullback.condition, reassoc_of% sq.w])
    exact ⟨⟨{
      l := pullback.lift y c hyφ
      fac_left := pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, hy])
        (by rw [Category.assoc, pullback.lift_snd, sq.w])
      fac_right := pullback.lift_snd _ _ _ }⟩⟩
  have := hp (initial.to C) (inferInstanceAs (Mono (initial.to C)))
  have sq : CommSq (initial.to _) (initial.to C) (pullback.snd φ ψ) (𝟙 C) :=
    ⟨initial.hom_ext _ _⟩
  exact ⟨sq.lift ≫ pullback.fst φ ψ, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, sq.fac_right, Category.id_comp]⟩

/-- A map out of a product, as a family of maps out of the second factor parametrised by the
first. -/
abbrev family {T L X : SSet.{u}} (f : T ⊗ L ⟶ X) : T ⟶ (ihom L).obj X :=
  curry ((β_ L T).hom ≫ f)

/-- The family of a map restricted along a map of parameters. -/
theorem family_whiskerRight {T T' L X : SSet.{u}} (t : T' ⟶ T) (f : T ⊗ L ⟶ X) :
    family (t ▷ L ≫ f) = t ≫ family f := by
  rw [← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc]

/-- The family of a map restricted in the second factor. -/
theorem family_whiskerLeft {T L L' X : SSet.{u}} (g : L' ⟶ L) (f : T ⊗ L ⟶ X) :
    family (T ◁ g ≫ f) = family f ≫ (MonoidalClosed.pre g).app X := by
  rw [curry_pre_app, BraidedCategory.braiding_naturality_left_assoc]

/-- The family of a composite. -/
theorem family_comp {T L X Y : SSet.{u}} (f : T ⊗ L ⟶ X) (q : X ⟶ Y) :
    family (f ≫ q) = family f ≫ (ihom L).map q := by
  rw [← curry_natural_right, Category.assoc]

/-- A map is determined by its family. -/
theorem family_injective {T L X : SSet.{u}} :
    Function.Injective (family : (T ⊗ L ⟶ X) → _) := fun _ _ h =>
  (cancel_epi _).1 (curry_injective h)

/-- Every family comes from a map. -/
theorem family_surjective {T L X : SSet.{u}} :
    Function.Surjective (family : (T ⊗ L ⟶ X) → _) := fun x =>
  ⟨(β_ T L).hom ≫ uncurry x, by
    rw [family, SymmetricCategory.symmetry_assoc, curry_uncurry]⟩

/-- An edge of a pullback of `q` over a degenerate edge is invertible as soon as its image in the
fibre of `q` is. -/
theorem isInvertibleEdge_pullback (q : D ⟶ S) (c : K ⟶ S) (k : K _⦋0⦌)
    {e : (fibre q (c.app _ k) : SSet.{u}) _⦋1⦌}
    (he : (fibre q (c.app _ k) : SSet.{u}).IsInvertibleEdge e) (f : Δ[1] ⟶ pullback q c)
    (hf : SSet.yonedaEquiv (f ≫ pullback.fst q c) = e.1)
    (hf' : f ≫ pullback.snd q c = SSet.const k) :
    (pullback q c).IsInvertibleEdge (SSet.yonedaEquiv f) := by
  let j : (fibre q (c.app _ k) : SSet.{u}) ⟶ pullback q c :=
    pullback.lift (fibre q (c.app _ k)).ι (SSet.const k) (by rw [fibre_ι_comp, const_comp])
  have h : SSet.yonedaEquiv.symm e ≫ j = f := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst]
      refine SSet.yonedaEquiv.injective ?_
      rw [hf, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    · rw [Category.assoc, pullback.lift_snd, comp_const, hf']
  refine cast (congrArg (pullback q c).IsInvertibleEdge ?_)
    (LocalizationExistence.isInvertibleEdge_app j he)
  rw [← h, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- **Left horns of transformations over a base.**  Let `q : D ⟶ S` be an inner fibration and `a`
and `b` transformations over `S` of maps from `C` to `D`, with the same source.  If every component
of `a` is invertible in its fibre, then `a` and `b` are the sides `01` and `02` of a prism over
`S`. -/
theorem exists_prism_of_invertible (q : D ⟶ S) [InnerFibration q] (p : C ⟶ S)
    (a b : C ⊗ Δ[1] ⟶ D) (hab : ι₀ ≫ a = ι₀ ≫ b) (ha : a ≫ q = fst _ _ ≫ p)
    (hb : b ≫ q = fst _ _ ≫ p)
    (hinv : ∀ k : C _⦋0⦌, ∃ e : (fibre q (p.app _ k) : SSet.{u}) _⦋1⦌,
      e.1 = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a) ∧
        (fibre q (p.app _ k) : SSet.{u}).IsInvertibleEdge e) :
    ∃ σ : C ⊗ Δ[2] ⟶ D, C ◁ stdSimplex.δ 2 ≫ σ = a ∧ C ◁ stdSimplex.δ 1 ≫ σ = b ∧
      σ ≫ q = fst _ _ ≫ p := by
  obtain ⟨l, hl⟩ := exists_lift_of_boundary
    (lift ((ihom Δ[2]).map q) (lift ((MonoidalClosed.pre (stdSimplex.δ 2)).app D)
      ((MonoidalClosed.pre (stdSimplex.δ 1)).app D)))
    (lift (family (fst C Δ[2] ≫ p)) (lift (family a) (family b))) (by
      intro n c x hx
      obtain ⟨w, rfl⟩ := family_surjective x
      have hwq : w ≫ q = fst _ _ ≫ ∂Δ[n].ι ≫ c ≫ p := by
        have h := hx =≫ fst _ _
        simp only [Category.assoc, lift_fst] at h
        rw [← family_comp, ← family_whiskerRight, ← family_whiskerRight] at h
        rw [family_injective h, whiskerRight_fst_assoc, whiskerRight_fst_assoc]
      have hwa : _ ◁ stdSimplex.δ 2 ≫ w = (∂Δ[n].ι ≫ c) ▷ _ ≫ a := by
        have h := (hx =≫ snd _ _) =≫ fst _ _
        simp only [Category.assoc, lift_fst, lift_snd] at h
        rw [← family_whiskerLeft, ← Category.assoc, ← family_whiskerRight] at h
        exact family_injective h
      have hwb : _ ◁ stdSimplex.δ 1 ≫ w = (∂Δ[n].ι ≫ c) ▷ _ ≫ b := by
        have h := (hx =≫ snd _ _) =≫ snd _ _
        simp only [Category.assoc, lift_snd] at h
        rw [← family_whiskerLeft, ← Category.assoc, ← family_whiskerRight] at h
        exact family_injective h
      have hΔ : Quasicategory (Δ[n] : SSet.{u}) := SSet.ChainColimit.quasicategory_stdSimplex n
      have hπ : InnerFibration (pullback.snd q (c ≫ p)) :=
        ⟨innerFibrations.pullback_snd _ _ (mem_innerFibrations q)⟩
      have hpair : ∀ {T : SSet.{u}} (f : T ⟶ D) (g : T ⟶ Δ[n]), f ≫ q = g ≫ c ≫ p →
          ∃ h : T ⟶ pullback q (c ≫ p), h ≫ pullback.fst _ _ = f ∧ h ≫ pullback.snd _ _ = g :=
        fun f g h => ⟨pullback.lift f g h, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
      obtain ⟨a', ha₁, ha₂⟩ := hpair (c ▷ Δ[1] ≫ a) (fst _ _) (by
        rw [Category.assoc, ha, whiskerRight_fst_assoc])
      obtain ⟨b', hb₁, hb₂⟩ := hpair (c ▷ Δ[1] ≫ b) (fst _ _) (by
        rw [Category.assoc, hb, whiskerRight_fst_assoc])
      obtain ⟨w', hw₁, hw₂⟩ := hpair w (fst _ _ ≫ ∂Δ[n].ι) (by rw [hwq, Category.assoc])
      obtain ⟨σ, hσ₂, hσ₁, hσw, hσq⟩ := exists_prism_extension ∂Δ[n].ι (pullback.snd q (c ≫ p))
        a' b'
        (pullback.hom_ext
          (by rw [Category.assoc, Category.assoc, ha₁, hb₁, ι₀_comp_assoc, ι₀_comp_assoc, hab])
          (by rw [Category.assoc, Category.assoc, ha₂, hb₂]))
        (fun k => by
          obtain ⟨e, he, hei⟩ := hinv (c.app _ k)
          refine isInvertibleEdge_pullback q (c ≫ p) k hei _ ?_ ?_
          · rw [Category.assoc, ha₁, lift_whiskerRight_assoc, const_comp]
            exact he.symm
          · rw [Category.assoc, ha₂, lift_fst])
        w'
        (pullback.hom_ext
          (by rw [Category.assoc, Category.assoc, hw₁, ha₁, hwa, comp_whiskerRight_assoc])
          (by rw [Category.assoc, Category.assoc, hw₂, ha₂, whiskerLeft_fst_assoc,
            whiskerRight_fst]))
        (pullback.hom_ext
          (by rw [Category.assoc, Category.assoc, hw₁, hb₁, hwb, comp_whiskerRight_assoc])
          (by rw [Category.assoc, Category.assoc, hw₂, hb₂, whiskerLeft_fst_assoc,
            whiskerRight_fst]))
        (fst _ _) (by rw [whiskerLeft_fst, ha₂]) (by rw [whiskerLeft_fst, hb₂])
        (by rw [hw₂, whiskerRight_fst])
      refine ⟨family (σ ≫ pullback.fst _ _), ?_, ?_⟩
      · rw [← family_whiskerRight, reassoc_of% hσw, hw₁]
      · rw [comp_lift, comp_lift, comp_lift, comp_lift, ← family_comp, ← family_whiskerLeft,
          ← family_whiskerLeft, ← family_whiskerRight, ← family_whiskerRight,
          ← family_whiskerRight, reassoc_of% hσ₂, reassoc_of% hσ₁, ha₁, hb₁, Category.assoc,
          pullback.condition, reassoc_of% hσq, whiskerRight_fst_assoc])
  obtain ⟨σ, rfl⟩ := family_surjective l
  refine ⟨σ, family_injective ?_, family_injective ?_, family_injective ?_⟩
  · rw [family_whiskerLeft]
    have := (hl =≫ snd _ _) =≫ fst _ _
    simpa using this
  · rw [family_whiskerLeft]
    have := (hl =≫ snd _ _) =≫ snd _ _
    simpa using this
  · rw [family_comp]
    have := hl =≫ fst _ _
    simpa using this

end ComparisonTheorems.EquivalentOver
