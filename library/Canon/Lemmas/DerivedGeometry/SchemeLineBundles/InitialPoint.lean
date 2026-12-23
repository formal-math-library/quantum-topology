import Canon.Lemmas.DerivedGeometry.SchemeStackCover.OpenPoints

/-!
# Opens of a scheme corepresented by an affine point are affine

Let `P` be a class of affine points of a scheme over a ring, closed under maps, which for points
landing in an affine open says that the point lands in an open `W`.  If `P` has an initial point,
then `W` is affine: the point lands in `W` and is an isomorphism over each affine open of `W`.

## Main results

* `AlgebraicGeometry.Scheme.exists_isField_point`: the points of a scheme as affine points.
* `AlgebraicGeometry.Scheme.isAffineOpen_of_isInitial`.
-/

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- Maps of spectra are maps of algebras. -/
theorem exists_algSpec_map_eq {B R : CommAlgCat.{u} k}
    (j : (algSpec (CommRingCat.of k)).obj (op R) ⟶ (algSpec (CommRingCat.of k)).obj (op B)) :
    ∃ g : B ⟶ R, (algSpec (CommRingCat.of k)).map g.op = j :=
  ⟨((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage j).unop,
    Functor.FullyFaithful.map_preimage (algSpec.fullyFaithful (R := CommRingCat.of k)) j⟩

/-- Every point of a scheme is that of an affine point with values in a field. -/
theorem exists_isField_point (p : X.left) :
    ∃ x : ((schemePoints (CommRingCat.of k)).obj X).Elements,
      IsField x.1 ∧ ∀ q, x.2.left q = p := by
  let ψ := Spec.preimage (X.left.fromSpecResidueField p ≫ X.hom)
  let _ : Algebra k (X.left.residueField p) := ψ.hom.toAlgebra
  exact ⟨((schemePoints (CommRingCat.of k)).obj X).elementsMk
    (CommAlgCat.of k (X.left.residueField p))
    (Over.homMk (X.left.fromSpecResidueField p) (Spec.map_preimage _).symm),
    Field.toIsField (X.left.residueField p), fun q => X.left.fromSpecResidueField_apply p q⟩

/-- Near a point of its spectrum an affine point maps to one that lands in a given open. -/
theorem exists_point_preimage_eq_top (x : ((schemePoints (CommRingCat.of k)).obj X).Elements)
    (q) {V : X.left.Opens} (hq : x.2.left q ∈ V) :
    ∃ (y : ((schemePoints (CommRingCat.of k)).obj X).Elements) (_ : x ⟶ y),
      y.2.left ⁻¹ᵁ V = ⊤ ∧ x.2.left q ∈ Set.range y.2.left := by
  obtain ⟨U, hU, hqU, hUV⟩ := exists_isAffineOpen_mem_and_subset (x := q) (U := x.2.left ⁻¹ᵁ V) hq
  obtain ⟨B, j, hj, hr⟩ := exists_algSpec_range_eq hU
  obtain ⟨g, hg⟩ := exists_algSpec_map_eq j
  refine ⟨((schemePoints (CommRingCat.of k)).obj X).elementsMk B (j ≫ x.2),
    CategoryOfElements.homMk _ _ g (congrArg (· ≫ x.2) hg), top_le_iff.1 fun p _ => ?_, ?_⟩
  · exact hUV (hr.le ⟨p, rfl⟩)
  · obtain ⟨p, hp⟩ := hr.ge hqU
    exact ⟨p, congrArg x.2.left hp⟩

variable {W : X.left.Opens} {P : ObjectProperty ((schemePoints (CommRingCat.of k)).obj X).Elements}
  (hP : ∀ {x y}, (x ⟶ y) → P x → P y)
  (hW : ∀ x (V : X.left.Opens), IsAffineOpen V → x.2.left ⁻¹ᵁ V = ⊤ →
    (P x ↔ x.2.left ⁻¹ᵁ W = ⊤))

include hP hW in
/-- The points in the class land in the open. -/
theorem preimage_eq_top_of_points {x : ((schemePoints (CommRingCat.of k)).obj X).Elements}
    (hx : P x) : x.2.left ⁻¹ᵁ W = ⊤ := by
  refine top_le_iff.1 fun q _ => ?_
  obtain ⟨V, hV, hqV, -⟩ := exists_isAffineOpen_mem_and_subset (x := x.2.left q) (U := ⊤) trivial
  obtain ⟨y, f, hy, p, hp⟩ := exists_point_preimage_eq_top x q hqV
  have h := (hW y V hV hy).1 (hP f hx)
  exact (congrArg (· ∈ W) hp).mp (h.ge (trivial : p ∈ (⊤ : TopologicalSpace.Opens _)))

variable {B : CommAlgCat.{u} k} {p : (algSpec (CommRingCat.of k)).obj (op B) ⟶ X}
  (hp : P (((schemePoints (CommRingCat.of k)).obj X).elementsMk B p))
  (ho : IsInitial (⟨_, hp⟩ : P.FullSubcategory))

include ho in
/-- Two maps of spectra to the initial point are equal if they agree on the scheme. -/
theorem eq_of_comp_isInitial {R : CommAlgCat.{u} k}
    {a b : (algSpec (CommRingCat.of k)).obj (op R) ⟶ (algSpec (CommRingCat.of k)).obj (op B)}
    (h : a ≫ p = b ≫ p)
    (hb : P (((schemePoints (CommRingCat.of k)).obj X).elementsMk R (b ≫ p))) : a = b := by
  obtain ⟨g, hg⟩ := exists_algSpec_map_eq a
  obtain ⟨g', hg'⟩ := exists_algSpec_map_eq b
  let f : (⟨_, hp⟩ : P.FullSubcategory) ⟶ ⟨_, hb⟩ :=
    ObjectProperty.homMk (CategoryOfElements.homMk _ _ g ((congrArg (· ≫ p) hg).trans h))
  let f' : (⟨_, hp⟩ : P.FullSubcategory) ⟶ ⟨_, hb⟩ :=
    ObjectProperty.homMk (CategoryOfElements.homMk _ _ g' (congrArg (· ≫ p) hg'))
  have e : f = f' := ho.hom_ext f f'
  have e' : g = g' := congrArg (fun f => f.hom.1) e
  rw [← hg, ← hg', e']

include hW ho in
/-- Two maps to the spectrum of the initial point are equal if they agree on the scheme and land
in an affine open of `W`. -/
theorem eq_of_comp_isInitial_of_le {T : Over (Spec (CommRingCat.of k))}
    {a b : T ⟶ (algSpec (CommRingCat.of k)).obj (op B)} (h : a ≫ p = b ≫ p)
    {V : X.left.Opens} (hV : IsAffineOpen V) (hVW : V ≤ W) (hb : (b ≫ p).left ⁻¹ᵁ V = ⊤) :
    a = b := by
  refine Over.OverMorphism.ext (hom_ext_of_forall _ _ fun q => ?_)
  obtain ⟨U, hU, hqU, -⟩ := exists_isAffineOpen_mem_and_subset (x := q) (U := ⊤) trivial
  refine ⟨U, hqU, ?_⟩
  obtain ⟨R, j, hj, hr⟩ := exists_algSpec_range_eq hU
  have hjV : ((j ≫ b) ≫ p).left ⁻¹ᵁ V = ⊤ := top_le_iff.1 fun p _ =>
    hb.ge (trivial : j.left p ∈ (⊤ : TopologicalSpace.Opens _))
  have e : j ≫ a = j ≫ b := eq_of_comp_isInitial hp ho
    ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) h).trans (Category.assoc _ _ _).symm))
    ((hW (((schemePoints (CommRingCat.of k)).obj X).elementsMk R ((j ≫ b) ≫ p)) V hV hjV).2
      (top_le_iff.1 (hjV.ge.trans fun p hp => hVW hp)))
  have hι : IsOpenImmersion.lift j.left U.ι (by
      rw [Scheme.Opens.range_ι]
      exact hr.ge) ≫ j.left = U.ι := IsOpenImmersion.lift_fac _ _ _
  rw [← hι, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (congrArg CommaMorphism.left e)

include hP hW in
/-- **An open whose affine points have an initial one is affine.** -/
theorem isAffineOpen_of_isInitial {o : P.FullSubcategory} (ho : IsInitial o) :
    IsAffineOpen W := by
  obtain ⟨⟨B, p⟩, hp⟩ := o
  change (algSpec (CommRingCat.of k)).obj (op B) ⟶ X at p
  have hpW : p.left ⁻¹ᵁ W = ⊤ := preimage_eq_top_of_points
    (x := ((schemePoints (CommRingCat.of k)).obj X).elementsMk B p) hP hW hp
  have hr : ∀ {R : CommAlgCat.{u} k} (q : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X),
      q.left ⁻¹ᵁ W = ⊤ → Set.range q.left ⊆ Set.range W.ι := fun q hq => by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hq.ge (trivial : x ∈ (⊤ : TopologicalSpace.Opens _))
  let p' : ((algSpec (CommRingCat.of k)).obj (op B)).left ⟶ W :=
    IsOpenImmersion.lift W.ι p.left (hr p hpW)
  have hp' : p' ≫ W.ι = p.left := IsOpenImmersion.lift_fac _ _ _
  have hcov : ∀ w : W, ∃ V : X.left.Opens, IsAffineOpen V ∧ w.1 ∈ V ∧ V ≤ W := fun w =>
    exists_isAffineOpen_mem_and_subset w.2
  choose V hV hwV hVW using hcov
  choose R j hj hjr using fun w => exists_algSpec_range_eq (hV w)
  have hjV : ∀ w, (j w).left ⁻¹ᵁ V w = ⊤ := fun w => top_le_iff.1 fun x _ =>
    (hjr w).le ⟨x, rfl⟩
  have hjW : ∀ w, (j w).left ⁻¹ᵁ W = ⊤ := fun w => top_le_iff.1 ((hjV w).ge.trans fun x hx =>
    hVW w hx)
  let j' : ∀ w, ((algSpec (CommRingCat.of k)).obj (op (R w))).left ⟶ W := fun w =>
    IsOpenImmersion.lift W.ι (j w).left (hr (j w) (hjW w))
  have hj' : ∀ w, j' w ≫ W.ι = (j w).left := fun w => IsOpenImmersion.lift_fac _ _ _
  have hio : ∀ w, IsOpenImmersion (j' w) := fun w => by
    have := hj w
    rw [← hj' w] at this
    exact IsOpenImmersion.of_comp _ W.ι
  let 𝒰 : (W : Scheme.{u}).OpenCover :=
    { I₀ := W
      X := fun w => ((algSpec (CommRingCat.of k)).obj (op (R w))).left
      f := j'
      mem₀ := by
        rw [presieve₀_mem_precoverage_iff]
        refine ⟨fun w => ⟨w, ?_⟩, hio⟩
        obtain ⟨x, hx⟩ := (hjr w).ge (hwV w)
        exact ⟨x, Subtype.ext ((congrArg (fun f => f x) (hj' w)).trans hx)⟩ }
  have key : ∀ w : W, IsIso (pullback.snd p' (j' w)) := fun w => by
    have hPw : P (((schemePoints (CommRingCat.of k)).obj X).elementsMk (R w) (j w)) :=
      (hW (((schemePoints (CommRingCat.of k)).obj X).elementsMk (R w) (j w)) (V w) (hV w)
        (hjV w)).2 (hjW w)
    let g := (ho.to ⟨_, hPw⟩).hom
    have hg : (algSpec (CommRingCat.of k)).map g.1.op ≫ p = j w := g.2
    have hsec : ((algSpec (CommRingCat.of k)).map g.1.op).left ≫ p' = 𝟙 _ ≫ j' w := by
      rw [← cancel_mono W.ι, Category.assoc, hp', Category.id_comp, hj']
      exact congrArg CommaMorphism.left hg
    have : IsSplitEpi (pullback.snd p' (j' w)) :=
      ⟨⟨pullback.lift _ _ hsec, pullback.lift_snd _ _ _⟩⟩
    have : Mono (pullback.snd p' (j' w)) := ⟨fun {T} a b hab => pullback.hom_ext (by
      have h : (a ≫ pullback.fst p' (j' w)) ≫ p.left = (b ≫ pullback.fst p' (j' w)) ≫ p.left := by
        rw [← hp', ← Category.assoc, ← Category.assoc, Category.assoc a, Category.assoc b,
          pullback.condition, reassoc_of% hab]
      let T' : Over (Spec (CommRingCat.of k)) :=
        Over.mk ((b ≫ pullback.fst p' (j' w)) ≫ p.left ≫ X.hom)
      let a' : T' ⟶ (algSpec (CommRingCat.of k)).obj (op B) :=
        Over.homMk (a ≫ pullback.fst p' (j' w)) (by
          have := Over.w p
          change _ = (b ≫ pullback.fst p' (j' w)) ≫ p.left ≫ X.hom
          rw [← this, ← Category.assoc, ← Category.assoc, h, Category.assoc])
      let b' : T' ⟶ (algSpec (CommRingCat.of k)).obj (op B) :=
        Over.homMk (b ≫ pullback.fst p' (j' w)) (congrArg (_ ≫ ·) (Over.w p).symm)
      refine congrArg CommaMorphism.left (eq_of_comp_isInitial_of_le hW hp ho (a := a') (b := b')
        (Over.OverMorphism.ext h) (hV w) (hVW w) (top_le_iff.1 fun t _ => ?_))
      have e : (b ≫ pullback.fst p' (j' w)) ≫ p.left =
          (b ≫ pullback.snd p' (j' w)) ≫ (j w).left := by
        rw [← hp', ← hj', Category.assoc, Category.assoc, pullback.condition_assoc]
      exact (congrArg (fun f => f t ∈ V w) e).mpr ((hjV w).ge trivial)) hab⟩
    exact isIso_of_mono_of_isSplitEpi _
  have : IsIso p' := IsZariskiLocalAtTarget.of_openCover (P := .isomorphisms Scheme.{u})
    (𝒰 := 𝒰) key
  have : IsAffine ((algSpec (CommRingCat.of k)).obj (op B)).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  exact IsAffine.of_isIso (inv p')

end AlgebraicGeometry.Scheme
